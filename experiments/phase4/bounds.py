"""Outward decimal intervals with one-step padding around Decimal operations.
Decimal.ln and exp are faithfully rounded (< 1 ulp), so padding keeps bounds outward."""
from decimal import Decimal as D, getcontext, ROUND_HALF_EVEN
from fractions import Fraction as Q

getcontext().prec=48
getcontext().rounding=ROUND_HALF_EVEN
def dec(x):
    if isinstance(x,Q):
        return D(x.numerator)/D(x.denominator)
    return D(x)
def box(a,b):
    return I(a.next_minus(),b.next_plus())
class I:
    __slots__=('l','u')
    def __init__(self,a,b=None):
        if b is not None:
            self.l,self.u=a,b
        elif isinstance(a,I):
            self.l,self.u=a.l,a.u
        elif isinstance(a,Q):
            x=dec(a)
            self.l,self.u=x.next_minus(),x.next_plus()
        else:
            self.l=self.u=D(a)
    def __neg__(self):
        return I(self.u.copy_negate(),self.l.copy_negate())
    def __add__(self,b):
        b=I(b)
        return box(self.l+b.l,self.u+b.u)
    __radd__=__add__
    def __sub__(self,b):
        return self+-I(b)
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        b=I(b)
        v=self.l*b.l,self.l*b.u,self.u*b.l,self.u*b.u
        return box(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=I(b)
        if b.l<=0<=b.u:
            raise ArithmeticError('interval division by zero')
        return self*box(1/b.u,1/b.l)
    def __rtruediv__(self,a):
        return I(a)/self
    def ln(self):
        if self.l<=0:
            raise ArithmeticError('log domain')
        return box(self.l.ln(),self.u.ln())
    def exp(self):
        return box(self.l.exp(),self.u.exp())
    def sign(self):
        if self.l>0:return 1
        if self.u<0:return -1
        raise ArithmeticError('unresolved sign')
LN=I(2).ln()
def h(p):
    if p==0 or p==1:return I(0)
    if p==Q(1,2):return I(1)
    return -(I(p)*I(p).ln()+I(1-p)*I(1-p).ln())/LN
