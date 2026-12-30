import InfoAudit.Posterior

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

/- Binary input. The two rows may have zeros. All logs in this file are natural. -/
variable {ι : Type} [Fintype ι]
def Prob (v : ι → ℝ) := (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1
def Z (β : ℝ) (v d : ι → ℝ) := ∑ i, v i * exp (-β * d i)
def row (β : ℝ) (v d : ι → ℝ) (i : ι) := v i * exp (-β * d i) / Z β v d
def obj (β a b x y : ℝ) :=
  (a*(log a-log ((a+b)/2)+β*x) + b*(log b-log ((a+b)/2)+β*y))/2
def cost (β : ℝ) (a b x y : ι → ℝ) := ∑ i, obj β (a i) (b i) (x i) (y i)
def Bval (β : ℝ) (v x y : ι → ℝ) := -(log (Z β v x)+log (Z β v y))/2

theorem Zpos {v : ι → ℝ} (hv : Prob v) (β : ℝ) (d : ι → ℝ) : 0 < Z β v d := by
  have h : 0 < ∑ i, v i := by rw [hv.2];norm_num
  have ex : ∃ i, 0 < v i := by
    by_contra! no
    exact (not_le_of_gt h) (sum_nonpos (fun i _ => no i))
  obtain ⟨i,hp⟩ := ex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hv.1 j) (exp_pos _).le)
    ⟨i,mem_univ i,mul_pos hp (exp_pos _)⟩

theorem row_prob {v : ι → ℝ} (hv : Prob v) (β : ℝ) (d : ι → ℝ) :
    Prob (row β v d) := by
  have zp := Zpos hv β d
  exact ⟨fun i => div_nonneg (mul_nonneg (hv.1 i) (exp_pos _).le) zp.le,
    by unfold row; rw [← sum_div]; exact div_self zp.ne'⟩

theorem atomKL {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x-y ≤ x*(log x-log y) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]; linarith
  have a := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne'] at a
  have e := mul_le_mul_of_nonneg_right a h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at e
  linarith

theorem row_bound {a m z M : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hz : 0 < z)
    (hM : 0 < M) (β x : ℝ) :
    a-m*(exp (-β*x)/z)/M ≤ a*(log a-log m+β*x+log z+log M) := by
  have k := atomKL ha (show 0 < m*(exp (-β*x)/z)/M by positivity)
  rw [log_div (by positivity) hM.ne',log_mul hm.ne' (by positivity),
    log_div (exp_pos _).ne' hz.ne',log_exp] at k
  linarith

theorem point_lower {a b z t M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 < z) (ht : 0 < t) (hM : 0 < M) (β x y : ℝ)
    (dom : (exp (-β*x)/z+exp (-β*y)/t)/2 ≤ M) :
    a*(-log z-log M)/2+b*(-log t-log M)/2 ≤ obj β a b x y := by
  let m := (a+b)/2
  by_cases h : m=0
  · unfold m at h
    rw [show a=0 by linarith, show b=0 by linarith]
    simp [obj]
  have mp : 0 < m := lt_of_le_of_ne (by unfold m;positivity) (Ne.symm h)
  have h1 := row_bound ha mp hz hM β x
  have h2 := row_bound hb mp ht hM β y
  have v : m*(exp (-β*x)/z)/M+m*(exp (-β*y)/t)/M ≤ a+b := by
    rw [← add_div,div_le_iff₀ hM]
    unfold m at *
    linarith [mul_le_mul_of_nonneg_left dom mp.le]
  unfold m at h1 h2 v
  unfold obj
  linarith

theorem dual_lower {a b v : ι → ℝ} (ha : Prob a) (hb : Prob b) (hv : Prob v)
    (β : ℝ) (x y : ι → ℝ) {M : ℝ} (hM : 0 < M)
    (dom : ∀ i, (exp (-β*x i)/Z β v x+exp (-β*y i)/Z β v y)/2 ≤ M) :
    Bval β v x y-log M ≤ cost β a b x y := by
  have t := Finset.sum_le_sum (s:=univ) (fun i _ =>
    point_lower (ha.1 i) (hb.1 i) (Zpos hv β x) (Zpos hv β y) hM β (x i) (y i) (dom i))
  rw [sum_add_distrib,← sum_div,← sum_div,← sum_mul,← sum_mul,ha.2,hb.2] at t
  unfold Bval cost
  linarith

theorem point_upper {v z t : ℝ} (hv : 0 ≤ v) (hz : 0 < z) (ht : 0 < t)
    (β x y : ℝ) :
    let a := v*exp (-β*x)/z
    let b := v*exp (-β*y)/t
    obj β a b x y ≤ a*(-log z)/2+b*(-log t)/2 + (v-(a+b)/2) := by
  rcases hv.eq_or_lt with h|h
  · rw [← h];simp [obj]
  intro a b
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have al : log a = log v-β*x-log z := by
    unfold a;rw [log_div (by positivity) hz.ne',log_mul h.ne' (exp_pos _).ne',log_exp];ring
  have bl : log b = log v-β*y-log t := by
    unfold b;rw [log_div (by positivity) ht.ne',log_mul h.ne' (exp_pos _).ne',log_exp];ring
  have e := atomKL (show 0 ≤ (a+b)/2 by positivity) h
  unfold obj
  rw [al,bl]
  linarith

theorem primal_upper {v : ι → ℝ} (hv : Prob v) (β : ℝ) (x y : ι → ℝ) :
    cost β (row β v x) (row β v y) x y ≤ Bval β v x y := by
  have h : cost β (row β v x) (row β v y) x y ≤
      ∑ i, (row β v x i*(-log (Z β v x))/2 + row β v y i*(-log (Z β v y))/2 +
      (v i-(row β v x i+row β v y i)/2)) :=
    Finset.sum_le_sum fun i _ => point_upper (hv.1 i) (Zpos hv β x) (Zpos hv β y) β (x i) (y i)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_div,← sum_div,
    sum_add_distrib,← sum_mul,← sum_mul,(row_prob hv β x).2,(row_prob hv β y).2,hv.2] at h
  unfold Bval
  linarith

theorem budget_cert {β R I D B M : ℝ} (bp : 0 < β) (feasible : I ≤ R)
    (cert : B-log M ≤ I*log 2+β*D) : 1-D ≤ 1-(B-log M-R*log 2)/β := by
  apply sub_le_sub_left
  rw [div_le_iff₀ bp]
  linarith [mul_le_mul_of_nonneg_right feasible (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

end InfoAudit
