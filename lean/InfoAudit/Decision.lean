import Std

namespace InfoAudit.Ordered
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

/-- A leaf is one posterior, inner nodes take convex combinations. -/
inductive Mix (K : Type) where
  | leaf (q : K)
  | split (w : K) (left right : Mix K)

def E (f : K → K) : Mix K → K
  | .leaf q => f q
  | .split w x y => w * E f x + (1-w) * E f y

def Supported (P : K → Prop) : Mix K → Prop
  | .leaf q => P q
  | .split _ x y => Supported P x ∧ Supported P y

def Proper : Mix K → Prop
  | .leaf q => 0 ≤ q ∧ q ≤ 1
  | .split w x y => (0 < w ∧ w < 1) ∧ Proper x ∧ Proper y

theorem average_affine (x : Mix K) (a b : K) :
    E (fun q => a*q+b) x = a*E id x+b := by
  induction x with
  | leaf q => simp [E]
  | split w x y ix iy => simp only [E,ix,iy]; grind

theorem mono (x : Mix K) (f g : K → K) (ok : Proper x)
    (h : Supported (fun q => f q ≤ g q) x) : E f x ≤ E g x := by
  induction x with
  | leaf q => exact h
  | split w x y ix iy =>
    simp only [Proper,Supported,E] at *
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (ix ok.2.1 h.1) (show 0 ≤ w by grind)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (iy ok.2.2 h.2) (show 0 ≤ 1-w by grind)
    grind

theorem tight (x : Mix K) (f g : K → K) (ok : Proper x)
    (h : Supported (fun q => f q ≤ g q) x) :
    E f x = E g x ↔ Supported (fun q => f q = g q) x := by
  induction x with
  | leaf q => rfl
  | split w x y ix iy =>
    simp only [Proper,Supported,E] at *
    rw [← ix ok.2.1 h.1, ← iy ok.2.2 h.2]
    have l := mono x f g ok.2.1 h.1
    have r := mono y f g ok.2.2 h.2
    have w₀ := ok.1.1
    have w₁ : 0 < 1-w := by grind
    have A := OrderedRing.mul_le_mul_of_nonneg_left l (show 0 ≤ w by grind)
    have B := OrderedRing.mul_le_mul_of_nonneg_left r (show 0 ≤ 1-w by grind)
    constructor
    · intro e
      constructor
      · apply Classical.byContradiction; intro hn
        have hh := OrderedRing.mul_lt_mul_of_pos_left (show E f x < E g x by grind) w₀
        grind
      · apply Classical.byContradiction; intro hn
        have hh := OrderedRing.mul_lt_mul_of_pos_left (show E f y < E g y by grind) w₁
        grind
    · intro he; rw [he.1,he.2]

theorem support_map (x : Mix K) {P Q : K → Prop}
    (h : Supported P x) (i : ∀ t, P t → Q t) : Supported Q x := by
  induction x with
  | leaf q => exact i q h
  | split w x y ix iy =>
    simp only [Supported] at *
    exact ⟨ix h.1,iy h.2⟩

theorem all_unit (x : Mix K) (h : Proper x) :
    Supported (fun q => 0 ≤ q ∧ q ≤ 1) x := by
  induction x with
  | leaf q => exact h
  | split w x y ix iy =>
    simp only [Proper,Supported] at *
    exact ⟨ix h.2.1,iy h.2.2⟩

theorem zero_gain (x : Mix K) (F : K → K) (a b : K) (ok : Proper x)
    (mean : E id x = 1/2) (active : a*(1/2)+b=F (1/2))
    (upper : ∀ q, 0 ≤ q ∧ q ≤ 1 → a*q+b ≤ F q) :
    F (1/2) = E F x ↔ Supported (fun q => a*q+b = F q) x := by
  have hx := support_map x (all_unit x ok) upper
  have he := tight x (fun q => a*q+b) F ok hx
  rw [average_affine,mean,active] at he
  exact he

theorem unique_tie (a b c d q : K) (ne : a ≠ c)
    (atPrior : a*(1/2)+b=c*(1/2)+d) (atQ : a*q+b=c*q+d) : q=1/2 := by
  have z : (a-c)*(q-1/2)=0 := by grind
  grind

/-- Finite posterior realization: the two conditional rows are 2*w*q and 2*w*(1-q).
    Their sums are expectations, so they normalize for any mean-half posterior law. -/
theorem realize (x : Mix K) (h : E id x = 1/2) :
    E (fun q => 2*q+0) x = 1 ∧ E (fun q => (-2)*q+2) x = 1 := by
  rw [average_affine,average_affine,h]
  grind

theorem bayes (w q : K) (hw : 0 < w) (hq : 0 ≤ q ∧ q ≤ 1) :
    let a := 2*w*q
    let b := 2*w*(1-q)
    0 ≤ a ∧ 0 ≤ b ∧ (a+b)/2 = w ∧ a/(a+b)=q := by
  have ha := OrderedRing.mul_nonneg (show 0 ≤ 2*w by grind) hq.1
  have hb := OrderedRing.mul_nonneg (show 0 ≤ 2*w by grind) (show 0 ≤ 1-q by grind)
  dsimp
  have he : 2*w*q+2*w*(1-q)=2*w := by grind
  rw [he]
  have hd : 2*w ≠ 0 := by grind
  grind

def Chord (h : K → K) : Prop :=
  ∀ l u x, 0 ≤ l → u ≤ 1 → l < u → l ≤ x → x ≤ u →
    (u-x)*h l+(x-l)*h u ≤ (u-l)*h x

def W (l u : K) := (u-1/2)/(u-l)
def bound (h : K → K) (l u : K) := 1-(W l u*h l+(1-W l u)*h u)

theorem weight_eq (l u : K) (lu : l < u) : W l u*(u-l)=u-1/2 := by
  have h : u-l ≠ 0 := by grind
  unfold W
  grind

theorem threshold (x : Mix K) (h : K → K) (ch : Chord h)
    (ok : Proper x) (mean : E id x = 1/2) (l u : K)
    (l0 : 0 ≤ l) (u1 : u ≤ 1) (lu : l < u)
    (supp : Supported (fun q => l ≤ q ∧ q ≤ u) x) :
    1-E h x ≤ bound h l u := by
  let a := (h u-h l)/(u-l)
  let b := h l-a*l
  have d : 0 < u-l := by grind
  have ea : a*(u-l)=h u-h l := by
    have hne : u-l ≠ 0 := by grind
    unfold a; grind
  have hh : ∀ q, l ≤ q ∧ q ≤ u → a*q+b ≤ h q := by
    intro q hq
    have hc := ch l u q l0 u1 lu hq.1 hq.2
    have he : (u-l)*(a*q+b)=(u-q)*h l+(q-l)*h u := by
      have hz := congrArg (fun v => v*(q-l)) ea
      unfold b; dsimp at hz; grind
    apply Classical.byContradiction; intro hn
    have hh := OrderedRing.mul_lt_mul_of_pos_left (show h q < a*q+b by grind) d
    grind
  have hv := mono x (fun q => a*q+b) h ok (support_map x supp hh)
  rw [average_affine,mean] at hv
  have hz := congrArg (fun v => v*a) (weight_eq l u lu)
  have hw := congrArg (fun v => W l u*v) ea
  dsimp at hz hw
  unfold b at hv
  unfold bound
  grind

theorem endpoint_opt (h : K → K) (l u : K) (l0 : 0 ≤ l) (u1 : u ≤ 1)
    (lh : l < 1/2) (hu : 1/2 < u) :
    ∃ x : Mix K, Proper x ∧ E id x = 1/2 ∧
      Supported (fun q => l ≤ q ∧ q ≤ u) x ∧ 1-E h x = bound h l u := by
  have lu : l < u := by grind
  have hd : 0 < u-l := by grind
  have hw := weight_eq l u lu
  have hpos : 0 < W l u := by
    apply Classical.byContradiction; intro hn
    have hh := OrderedRing.mul_le_mul_of_nonneg_right (show W l u ≤ 0 by grind) (show 0 ≤ u-l by grind)
    grind
  have hlt : W l u < 1 := by
    apply Classical.byContradiction; intro hn
    have hh := OrderedRing.mul_le_mul_of_nonneg_right (show 1 ≤ W l u by grind) (show 0 ≤ u-l by grind)
    grind
  refine ⟨.split (W l u) (.leaf l) (.leaf u), ?_⟩
  simp only [Proper,Supported,E,id_eq,bound]
  grind

end InfoAudit.Ordered
