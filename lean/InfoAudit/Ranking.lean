import InfoAudit.Entropy

namespace InfoAudit.Ordered
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable (l : LogSpec K)
def cross (c b m p : K) := b-m*p-1+c*bits l p
def symValue (F : K → K) (p : K) := (F p + F (1-p))/2
def eraseValue (F : K → K) (e : K) := (1-e)*symValue F 0 + e*F (1/2)

theorem matched (F : K → K) (p b m : K) (s : symValue F p = b-m*p)
    (o : symValue F 0 = 1) :
    symValue F p - eraseValue F (bits l p) = cross l (1-F (1/2)) b m p := by
  unfold eraseValue cross;rw [s,o];grind

theorem flat_loses (c p : K) (c0 : 0 < c) (p0 : 0 ≤ p) (p2 : p < 1/2) :
    cross l c (1-c) 0 p < 0 := by
  have h := bitsMono l p (1/2) p0 p2 (by grind)
  rw [bitsHalf] at h
  have t := OrderedRing.mul_lt_mul_of_pos_left h c0
  unfold cross;grind

theorem edge_wins (c m p : K) (c0 : 0 < c) (p0 : 0 < p) (p1 : p < 1)
    (small : m*l.ln 2 < -c*l.ln p) : 0 < cross l c 1 m p := by
  have lp := l.mono (1-p) 1 (by grind) (by grind)
  rw [l.one] at lp
  have h := OrderedRing.mul_lt_mul_of_pos_left lp (show 0 < 1-p by grind)
  have j := OrderedRing.mul_lt_mul_of_pos_left h c0
  have t := OrderedRing.mul_lt_mul_of_pos_left small p0
  have r := bitsScale l p
  unfold ent at r
  have u := congrArg (fun a => c*a) r
  dsimp at u
  unfold cross
  apply Classical.byContradiction;intro no
  have w := OrderedRing.mul_le_mul_of_nonneg_right
    (show 1-m*p-1+c*bits l p ≤ 0 by grind) (show 0 ≤ l.ln 2 by have h2 := logTwo l; grind)
  grind

theorem one_sided_bound (q : K) (q0 : 0 < q) :
    q*(l.ln q + l.ln 2) ≤ q*(2*q-1) := by
  have e := l.prod 2 q (by grind) q0
  by_cases h : 2*q = 1
  · rw [h,l.one] at e
    have t := congrArg (fun x => q*x) e
    dsimp at t
    rw [h];grind
  have a := l.tangent (2*q) (by grind) h
  rw [e] at a
  have t := OrderedRing.mul_lt_mul_of_pos_left a q0
  grind

/-- A global quadratic upper bound replaces a Taylor remainder near 1/2. -/
theorem quadratic (p : K) (p0 : 0 < p) (p1 : p < 1) :
    (1-bits l p)*l.ln 2 ≤ (1-2*p)*(1-2*p) := by
  have a := one_sided_bound l p p0
  have b := one_sided_bound l (1-p) (by grind)
  have e := bitsScale l p
  unfold ent at e
  grind

theorem kink_wins (c k p t : K) (c0 : 0 < c) (p0 : 0 < p) (pt : p+t=1/2)
    (ht : 0 < t) (small : 4*c*t < k*l.ln 2) :
    c*(1-bits l p) < k*t := by
  have a := quadratic l p p0 (by grind)
  have b := OrderedRing.mul_le_mul_of_nonneg_left a (show 0 ≤ c by grind)
  have d := OrderedRing.mul_lt_mul_of_pos_right small ht
  have eq : (1-2*p)=2*t := by grind
  rw [eq] at b
  apply Classical.byContradiction;intro no
  have w := OrderedRing.mul_le_mul_of_nonneg_right (show k*t ≤ c*(1-bits l p) by grind)
    (show 0 ≤ l.ln 2 by have t2 := logTwo l;grind)
  grind

theorem segment_two_roots (c b m x y z : K) (c0 : 0 < c)
    (h0 : 0 ≤ x) (xy : x < y) (yz : y < z) (z1 : z ≤ 1)
    (hx : cross l c b m x = 0) (hz : cross l c b m z = 0) :
    0 < cross l c b m y := by
  have a := bitsChordStrict l x z y h0 z1 xy yz
  have d := OrderedRing.mul_lt_mul_of_pos_left a c0
  unfold cross at *
  have u := congrArg (fun t => (z-y)*t) hx
  have v := congrArg (fun t => (y-x)*t) hz
  dsimp at u v
  apply Classical.byContradiction;intro no
  have w := OrderedRing.mul_le_mul_of_nonneg_left (show b-m*y-1+c*bits l y ≤ 0 by grind)
    (show 0 ≤ z-x by grind)
  grind

/-- Log-odds stationary equation certifies strict global optimality on the piece. -/
theorem segment_peak (c b m x p : K) (c0 : 0 < c)
    (p0 : 0 < p) (p1 : p < 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) (ne : x ≠ p)
    (stat : c*(l.ln (1-p)-l.ln p)=m*l.ln 2) :
    cross l c b m x < cross l c b m p := by
  have a := ent_support l x p x0 x1 p0 p1 ne
  rw [←bitsScale,←bitsScale] at a
  have h := OrderedRing.mul_lt_mul_of_pos_left a c0
  have d := congrArg (fun t => t*(x-p)) stat
  dsimp at d
  unfold cross
  apply Classical.byContradiction; intro no
  have w := OrderedRing.mul_le_mul_of_nonneg_right
    (show b-m*p-1+c*bits l p ≤ b-m*x-1+c*bits l x by grind)
    (show 0 ≤ l.ln 2 by have t2 := logTwo l;grind)
  grind

theorem entropy_ratio (x y : K) (x0 : 0 < x) (xy : x < y) (y1 : y ≤ 1) :
    x*bits l y < y*bits l x := by
  have h := bitsChordStrict l 0 y x (by grind) y1 x0 xy
  have e : bits l 0=0 := by unfold bits;rw [ent0];grind
  rw [e] at h;grind

theorem crossing_unique (g x y : K) (g0 : 0 < g) (x0 : 0 < x) (y0 : 0 < y)
    (x1 : x ≤ 1) (y1 : y ≤ 1) (ex : g*bits l x=x) (ey : g*bits l y=y) :
    x=y := by
  have ax := congrArg (fun a => y*a) ex
  have ay := congrArg (fun a => x*a) ey
  dsimp at ax ay
  by_cases lt : x < y
  · have h := OrderedRing.mul_lt_mul_of_pos_left (entropy_ratio l x y x0 lt y1) g0
    grind
  by_cases gt : y < x
  · have h := OrderedRing.mul_lt_mul_of_pos_left (entropy_ratio l y x y0 gt x1) g0
    grind
  grind

end InfoAudit.Ordered
