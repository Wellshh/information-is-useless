import InfoAudit.Blahut
noncomputable section
namespace InfoAudit
open Finset
set_option maxHeartbeats 1800000

open Real
variable {A : Type} [Fintype A]

def mid (a b : A → ℝ) (i : A) := (a i+b i)/2
def update (β : ℝ) (x y v : A → ℝ) := mid (row β v x) (row β v y)
def pot (u v : A → ℝ) := ∑ i, u i*(log (u i)-log (v i))
def Full (v : A → ℝ) := Prob v ∧ ∀ i, 0 < v i

theorem mid_prob {a b : A → ℝ} (ha : Prob a) (hb : Prob b) : Prob (mid a b) := by
  refine ⟨fun i => div_nonneg (add_nonneg (ha.1 i) (hb.1 i)) (by norm_num),?_⟩
  unfold mid
  rw [←sum_div,sum_add_distrib,ha.2,hb.2];norm_num

theorem update_full (β : ℝ) (x y : A → ℝ) {v : A → ℝ} (hv : Full v) :
    Full (update β x y v) := by
  refine ⟨mid_prob (row_prob hv.1 _ _) (row_prob hv.1 _ _),?_⟩
  intro i
  have a := Zpos hv.1 β x
  have b := Zpos hv.1 β y
  have h := hv.2 i
  unfold update mid row;positivity

theorem pot_nonneg {u v : A → ℝ} (hu : Prob u) (hv : Full v) : 0 ≤ pot u v := by
  have h := sum_le_sum (s:=univ) (fun i _ => atomKL (hu.1 i) (hv.2 i))
  rw [sum_sub_distrib,hu.2,hv.1.2,sub_self] at h;exact h

theorem marginal_lower (β : ℝ) (x y : A → ℝ) {a b : A → ℝ}
    (ha : Prob a) (hb : Prob b) (m : Full (mid a b)) :
    Bval β (mid a b) x y ≤ cost β a b x y := by
  let v := mid a b
  have h (i : A) :
      a i*(-log (Z β v x))/2+b i*(-log (Z β v y))/2 +
      (v i-(row β v x i+row β v y i)/2) ≤ obj β (a i) (b i) (x i) (y i) := by
    have u := row_bound (ha.1 i) (m.2 i) (Zpos m.1 β x) zero_lt_one β (x i)
    have t := row_bound (hb.1 i) (m.2 i) (Zpos m.1 β y) zero_lt_one β (y i)
    simp only [log_one,div_one,add_zero,←mul_div_assoc] at u t
    change _ ≤ (a i*(log (a i)-log (v i)+β*x i)+b i*(log (b i)-log (v i)+β*y i))/2
    have e : v i=(a i+b i)/2 := rfl
    unfold row
    unfold v at *
    linarith
  have z := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,←sum_div,←sum_div,←sum_div,
      sum_add_distrib,←sum_mul,←sum_mul,ha.2,hb.2,(row_prob m.1 β x).2,(row_prob m.1 β y).2,m.1.2] at z
  unfold Bval cost
  unfold v at z
  linarith

/-- One-step regret relative to an arbitrary fixed test channel. -/
theorem regret_step (β : ℝ) (x y : A → ℝ) {a b v : A → ℝ}
    (ha : Prob a) (hb : Prob b) (hv : Full v) :
    Bval β v x y-cost β a b x y ≤ pot (mid a b) v-pot (mid a b) (update β x y v) := by
  have h (i : A) :
      a i*(-log (Z β v x))/2+b i*(-log (Z β v y))/2-obj β (a i) (b i) (x i) (y i) ≤
      mid a b i*(log (mid a b i)-log (v i))-
      mid a b i*(log (mid a b i)-log (update β x y v i)) := by
    have z := Zpos hv.1 β x
    have t := Zpos hv.1 β y
    have vi := hv.2 i
    have ui := (update_full β x y hv).2 i
    have e : (exp (-β*x i)/Z β v x + exp (-β*y i)/Z β v y)/2 = update β x y v i/v i := by
      unfold update mid row
      rw [eq_div_iff vi.ne']
      ring
    have l := point_lower (ha.1 i) (hb.1 i) z t (div_pos ui vi) β (x i) (y i) e.le
    rw [log_div ui.ne' vi.ne'] at l
    unfold mid;linarith
  have r := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,←sum_div,←sum_div,←sum_mul,
    ←sum_mul,ha.2,hb.2] at r
  unfold Bval cost pot
  linarith
end InfoAudit
