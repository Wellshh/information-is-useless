import InfoAudit.RateDistortion

import InfoAudit.Blahut
noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

theorem split_log {w p : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ p) :
    2*w*p*(log (2*w*p)-log w)=2*w*p*(log 2+log p) := by
  rcases hw.eq_or_lt with h|h
  · rw [←h];ring
  rcases hp.eq_or_lt with z|z
  · rw [←z];ring
  rw [log_mul (by positivity) z.ne',log_mul (by norm_num) h.ne']
  ring

theorem cost_identity {w p : ℝ} (hw : 0 ≤ w) (hp : p ∈ Icc (0:ℝ) 1)
    (β x y : ℝ) :
    obj β (2*w*p) (2*w*(1-p)) x y =
    w*log 2-w*bits p*log 2+β*(w*line x y p) := by
  unfold obj line bits Real.binEntropy
  rw [show (2*w*p+2*w*(1-p))/2=w by ring]
  simp only [Real.log_inv]
  rw [←mul_div_assoc,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  linarith [split_log hw hp.1,split_log hw (sub_nonneg.mpr hp.2)]

variable {A : Type} [Fintype A]
theorem posterior_bound (P : Law A) (β : ℝ) (x y v : A → ℝ) (hv : Prob v)
    {M : ℝ} (hM : 0 < M)
    (dom : ∀ i, (exp (-β*x i)/Z β v x+exp (-β*y i)/Z β v y)/2 ≤ M) :
    Bval β v x y-log M ≤ info P*log 2+β*payoff x y P := by
  let a := fun i => 2*P.w i*P.q i
  let b := fun i => 2*P.w i*(1-P.q i)
  have ha : Prob a := by
    refine ⟨fun i => mul_nonneg (mul_nonneg (by norm_num) (P.nn i)) (P.valid i).1,?_⟩
    unfold a
    simp_rw [mul_assoc]
    rw [←mul_sum]
    change 2*avg P.w P.q=1
    rw [P.mean];norm_num
  have hb : Prob b := by
    refine ⟨fun i => mul_nonneg (mul_nonneg (by norm_num) (P.nn i)) (sub_nonneg.mpr (P.valid i).2),?_⟩
    unfold b
    simp_rw [mul_assoc,mul_sub,mul_one]
    rw [sum_sub_distrib,←mul_sum,←mul_sum,P.unit]
    change 2*1-2*avg P.w P.q=1
    rw [P.mean];norm_num
  have z := dual_lower ha hb hv β x y hM dom
  unfold cost a b at z
  simp_rw [fun i => cost_identity (P.nn i) (P.valid i) β (x i) (y i)] at z
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←sum_mul,←mul_sum,P.unit] at z
  unfold info payoff avg
  linarith

theorem BA_frontier [Nonempty A] [DecidableEq A] (F : ℝ → ℝ) (u v : A → ℝ)
    {R : ℝ} (hr : 0 ≤ R)
    (upper : ∀ a, ∀ q ∈ Icc (0:ℝ) 1, line (u a) (v a) q ≤ F q)
    (attain : ∀ q ∈ Icc (0:ℝ) 1, ∃ a, line (u a) (v a) q = F q)
    (ref : A → ℝ) (href : Prob ref) {β M : ℝ} (bp : 0 < β) (mp : 0 < M)
    (dom : ∀ i, (exp (-β*(1-u i))/Z β ref (fun j => 1-u j)+
      exp (-β*(1-v i))/Z β ref (fun j => 1-v j))/2 ≤ M)
    {ι : Type} [Fintype ι] (Q : Law ι) (hq : info Q ≤ R) :
    avg Q.w (fun i => F (Q.q i)) ≤
      1-(Bval β ref (fun i => 1-u i) (fun i => 1-v i)-log M-R*log 2)/β := by
  obtain ⟨P,hp,_,_,h⟩ := decision_frontier F u v hr upper attain
  have e := posterior_bound P β (fun i => 1-u i) (fun i => 1-v i) ref href mp dom
  exact (h ι Q hq).trans (budget_cert bp hp e)
end InfoAudit
