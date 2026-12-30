import InfoAudit.Ranking

namespace InfoAudit.Ordered
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable (l : LogSpec K)

theorem weakKL (x y : K) (x0 : 0 ≤ x) (y0 : 0 < y) :
    x-y ≤ x*(l.ln x-l.ln y) := by
  by_cases h : x=y
  · rw [h];grind
  have a := kl_atom l x y x0 y0 h
  grind

/-- A normalized dual weight, with log normalizers supplied in nats.
    Its two coordinates may sum to strictly less than one. -/
theorem dual_leaf (q β a b A B M x y : K)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (xp : 0 < x) (yp : 0 < y) (sub : x+y ≤ 1)
    (hx : l.ln x = -β*a-A-M-l.ln 2) (hy : l.ln y = -β*b-B-M-l.ln 2) :
    (B-A)*q+(-B-M) ≤ l.ln 2-ent l q+β*(q*a+(1-q)*b) := by
  have ka := weakKL l q x q0 xp
  have kb := weakKL l (1-q) y (by grind) yp
  rw [hx] at ka
  rw [hy] at kb
  unfold ent
  grind

theorem combine (x : Mix K) (a b c : K) (f g : K → K) :
    E (fun q => a*f q+b*g q+c) x = a*E f x+b*E g x+c := by
  induction x with
  | leaf q => rfl
  | split w x y ix iy => simp only [E,ix,iy];grind

/-- For each output, d is the conditional expected distortion. The
    certificate need only be verified on the support of the given channel. -/
theorem dual_average (x : Mix K) (ok : Proper x) (mean : E id x = 1/2)
    (d : K → K) (β A B M : K)
    (cert : Supported (fun q => (B-A)*q+(-B-M) ≤
      (-l.ln 2)*bits l q+β*d q+l.ln 2) x) :
    -(A+B)/2-M ≤ (1-E (bits l) x)*l.ln 2+β*E d x := by
  have t := mono x (fun q => (B-A)*q+(-B-M))
    (fun q => (-l.ln 2)*bits l q+β*d q+l.ln 2) ok cert
  rw [average_affine,mean,combine] at t
  have hB : 2*B*(1/2)=B := by rw [show 2*B*(1/2)=B*(2*(1/2)) by grind, show (2:K)*(1/2)=1 by grind];grind
  grind

theorem budget_upper (D I R β J U : K) (bp : 0 < β) (feas : I ≤ R)
    (dual : J ≤ I*l.ln 2+β*D) (eqn : (1-U)*β = J-R*l.ln 2) :
    1-D ≤ U := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right feas (show 0 ≤ l.ln 2 by have a:=logTwo l;grind)
  apply Classical.byContradiction;intro hn
  have w := OrderedRing.mul_lt_mul_of_pos_right (show U < 1-D by grind) bp
  grind

/-- Support function bound for arbitrary finite mixtures of BSCs. -/
theorem symmetric_price (x : Mix K) (ok : Proper x) (F : K → K) (ρ U R : K)
    (hp : 0 ≤ ρ) (feas : 1-E (bits l) x ≤ R)
    (cert : Supported (fun p => 1*symValue F p+ρ*bits l p+(-ρ) ≤ 0*p+U) x) :
    E (symValue F) x ≤ U+ρ*R := by
  have h := mono x (fun p => 1*symValue F p+ρ*bits l p+(-ρ)) (fun p => 0*p+U) ok cert
  rw [combine,average_affine] at h
  have w := OrderedRing.mul_le_mul_of_nonneg_left feas hp
  grind

theorem tangent_bound (p t g : K) (tp : 0 < t) (th : t < 1/2)
    (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (plateau : l.ln 2 ≤ ent l t+(l.ln (1-t)-l.ln t)*(g-t)) :
    ∀ d, (d=p ∨ d=1-p ∨ d=g) →
      ent l p ≤ ent l t+(l.ln (1-t)-l.ln t)*(d-t) := by
  intro d hd
  have s : ∀ q, 0 ≤ q → q ≤ 1 →
      ent l q ≤ ent l t+(l.ln (1-t)-l.ln t)*(q-t) := by
    intro q q0 q1
    by_cases e : q=t
    · rw [e];grind
    have h := ent_support l q t q0 q1 tp (by grind) e
    grind
  rcases hd with h|h|h
  · rw [h];exact s _ p0 p1
  · rw [h,←entFlip l p];exact s _ (by grind) (by grind)
  · rw [h]
    by_cases e : p=1/2
    · rw [e,entHalf];exact plateau
    have a := ent_support l p (1/2) p0 p1 (by grind) (by grind) e
    rw [entHalf, show (1:K)-1/2=1/2 by grind] at a
    grind

theorem time_share (t g w : K) :
    let x := Mix.split w (.split (1/2) (.leaf t) (.leaf (1-t))) (.leaf (1/2))
    E id x=1/2 ∧ 1-E (bits l) x=w*(1-bits l t) ∧
    w*t+(1-w)*g = g-w*(g-t) := by
  simp only [E,id_eq,bitsHalf,bitsFlip]
  constructor
  · grind
  constructor <;> grind

end InfoAudit.Ordered
