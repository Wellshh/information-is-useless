import InfoAudit.Decision

namespace InfoAudit.Ordered
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

/-- Elementary properties of a natural logarithm. No entropy, concavity or
    decision-theoretic assumption is part of this interface. -/
structure LogSpec (K : Type) [Field K] [LE K] [LT K] where
  ln : K → K
  one : ln 1 = 0
  prod : ∀ x y, 0 < x → 0 < y → ln (x*y) = ln x + ln y
  mono : ∀ x y, 0 < x → x < y → ln x < ln y
  tangent : ∀ x, 0 < x → x ≠ 1 → ln x < x-1

variable (l : LogSpec K)

def ent (p : K) := -p*l.ln p - (1-p)*l.ln (1-p)
def bits (p : K) := ent l p/l.ln 2

theorem logTwo : 0 < l.ln 2 := by
  have h := l.mono 1 2 (by grind) (by grind)
  rw [l.one] at h
  exact h

theorem ent0 : ent l 0 = 0 := by
  unfold ent
  have z : (1:K)-0=1 := by grind
  rw [z,l.one]; grind

theorem entFlip (p : K) : ent l (1-p) = ent l p := by
  unfold ent
  rw [show 1-(1-p)=p by grind]; grind

theorem entHalf : ent l (1/2) = l.ln 2 := by
  have a := l.prod 2 (1/2) (by grind) (by grind)
  rw [show (2:K)*(1/2)=1 by grind,l.one] at a
  unfold ent
  rw [show (1:K)-1/2=1/2 by grind]
  grind

theorem bitsScale (p : K) : bits l p * l.ln 2 = ent l p := by
  have h := logTwo l
  have h' : l.ln 2 ≠ 0 := by grind
  unfold bits; grind

theorem bitsHalf : bits l (1/2) = 1 := by
  unfold bits;rw [entHalf];have h := logTwo l;grind

theorem bitsFlip (p : K) : bits l (1-p) = bits l p := by
  unfold bits; rw [entFlip]

theorem log_ratio (x y : K) (x0 : 0 < x) (y0 : 0 < y) :
    0 < x/y ∧ l.ln (x/y) = l.ln x - l.ln y := by
  have hy : y ≠ 0 := by grind
  have hxy : x/y*y=x := by grind
  have h : 0 < x/y := by
    apply Classical.byContradiction; intro hn
    have e := OrderedRing.mul_le_mul_of_nonneg_right (show x/y ≤ 0 by grind) (show 0 ≤ y by grind)
    grind
  have e := l.prod (x/y) y h y0
  rw [hxy] at e; grind

theorem kl_atom (x y : K) (x0 : 0 ≤ x) (y0 : 0 < y) (ne : x ≠ y) :
    x-y < x*(l.ln x-l.ln y) := by
  by_cases z : x=0
  · rw [z]; grind
  have xp : 0 < x := by grind
  have a := log_ratio l y x y0 xp
  have e : y/x*x=y := by grind
  have d : y/x ≠ 1 := by grind
  have b := l.tangent _ a.1 d
  rw [a.2] at b
  have t := OrderedRing.mul_lt_mul_of_pos_right b xp
  grind

theorem ent_support (x y : K) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (y0 : 0 < y) (y1 : y < 1) (ne : x ≠ y) :
    ent l x < ent l y + (l.ln (1-y)-l.ln y)*(x-y) := by
  have a := kl_atom l x y x0 y0 ne
  have b := kl_atom l (1-x) (1-y) (by grind) (by grind) (by grind)
  unfold ent;grind

theorem entChordStrict (a b x : K) (a0 : 0 ≤ a) (b1 : b ≤ 1)
    (ax : a < x) (xb : x < b) :
    (b-x)*ent l a+(x-a)*ent l b < (b-a)*ent l x := by
  have ha := ent_support l a x a0 (by grind) (by grind) (by grind) (by grind)
  have hb := ent_support l b x (by grind) b1 (by grind) (by grind) (by grind)
  have z := OrderedRing.mul_lt_mul_of_pos_left ha (show 0 < b-x by grind)
  have w := OrderedRing.mul_lt_mul_of_pos_left hb (show 0 < x-a by grind)
  grind

theorem bitsChordStrict (a b x : K) (a0 : 0 ≤ a) (b1 : b ≤ 1)
    (ax : a < x) (xb : x < b) :
    (b-x)*bits l a+(x-a)*bits l b < (b-a)*bits l x := by
  have h := entChordStrict l a b x a0 b1 ax xb
  rw [← bitsScale,← bitsScale l b,← bitsScale l x] at h
  apply Classical.byContradiction; intro hn
  have e := OrderedRing.mul_le_mul_of_nonneg_right
    (show (b-a)*bits l x ≤ (b-x)*bits l a+(x-a)*bits l b by grind)
    (show 0 ≤ l.ln 2 by have t := logTwo l; grind)
  grind

theorem bitsChord : Chord (bits l) := by
  intro a b x a0 b1 ab ax xb
  by_cases u : a=x
  · subst x; grind
  by_cases v : x=b
  · subst x; grind
  have e := bitsChordStrict l a b x a0 b1 (by grind) (by grind)
  grind

theorem bitsMono (a b : K) (a0 : 0 ≤ a) (ab : a < b) (b2 : b ≤ 1/2) :
    bits l a < bits l b := by
  have t := bitsChordStrict l a (1-a) b a0 (by grind) ab (by grind)
  rw [bitsFlip] at t
  apply Classical.byContradiction; intro hn
  have w := OrderedRing.mul_le_mul_of_nonneg_left
    (show bits l b ≤ bits l a by grind) (show 0 ≤ 1-a-a by grind)
  grind

theorem threshold_bits (x : Mix K) (ok : Proper x) (mean : E id x = 1/2)
    (a b : K) (a0 : 0 ≤ a) (b1 : b ≤ 1) (ab : a < b)
    (supp : Supported (fun q => a ≤ q ∧ q ≤ b) x) :
    1-E (bits l) x ≤ bound (bits l) a b :=
  threshold x (bits l) (bitsChord l) ok mean a b a0 b1 ab supp

theorem guess_error (p : K) (p0 : 0 < p) (p2 : p < 1/2) :
    2*p < bits l p := by
  have t := bitsChordStrict l 0 (1/2) p (by grind) (by grind) p0 p2
  have z : bits l 0 = 0 := by unfold bits; rw [ent0];grind
  rw [z,bitsHalf] at t
  have e := OrderedRing.mul_lt_mul_of_pos_left t (show (0:K) < 2 by grind)
  have d : (2:K)*(1/2)*bits l p=bits l p := by rw [show (2:K)*(1/2)=1 by grind];grind
  grind

end InfoAudit.Ordered
