import InfoAudit.Channels
noncomputable section
namespace InfoAudit
open Finset
set_option maxHeartbeats 1800000

open Set Real
def rem2 (x : ℝ) := log 2-binEntropy (1/2-x)-2*x^2
def remD (x : ℝ) := log (1/2+x)-log (1/2-x)-4*x

theorem first_derivative {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1/4) :
    HasDerivAt rem2 (remD x) x := by
  have d := (hasDerivAt_const x (1/2:ℝ)).sub (hasDerivAt_id' x)
  have h := (Real.hasDerivAt_binEntropy (p:=1/2-x) (by linarith) (by linarith)).comp x d
  have k := ((hasDerivAt_const x (log 2)).sub h).sub (((hasDerivAt_id' x).pow 2).const_mul 2)
  convert k using 1
  unfold remD
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show (1:ℝ)-(1/2-x)=1/2+x by ring];ring

theorem second_derivative {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1/4) :
    HasDerivAt remD (16*x^2/(1-4*x^2)) x := by
  have a : 0 < 1/2+x := by linarith
  have b : 0 < 1/2-x := by linarith
  have c : 0 < 1-4*x^2 := by nlinarith
  have d := ((hasDerivAt_const x (1/2:ℝ)).add (hasDerivAt_id' x)).log a.ne'
  have e := ((hasDerivAt_const x (1/2:ℝ)).sub (hasDerivAt_id' x)).log b.ne'
  have k := (d.sub e).sub ((hasDerivAt_id' x).const_mul 4)
  convert k using 1
  change _ = (0+1)/(1/2+x)-(0-1)/(1/2-x)-4*1
  rw [div_eq_iff c.ne',sub_mul,sub_mul,
      show 1-4*x^2=(1/2+x)*(2-4*x) by ring,←mul_assoc,div_mul_cancel₀ _ a.ne',
      show (1/2+x)*(2-4*x)=(1/2-x)*(2+4*x) by ring,←mul_assoc _ (1/2-x),div_mul_cancel₀ _ b.ne']
  ring

theorem entropy_remainder {t : ℝ} (tp : 0 ≤ t) (tu : t ≤ 1/4) :
    0 ≤ (1-bits (1/2-t))*log 2-2*t^2 ∧
    (1-bits (1/2-t))*log 2-2*t^2 ≤ 32*t^4 := by
  have z : rem2 0=0 := by simp [rem2,Real.binEntropy_two_inv]
  have d : remD 0=0 := by unfold remD;ring_nf
  have scale : (1-bits (1/2-t))*log 2-2*t^2 = rem2 t := by
    unfold bits rem2
    rw [sub_mul,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',one_mul]
  rw [scale]
  rcases tp.eq_or_lt with h|h
  · rw [←h,z];norm_num
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope rem2 remD h
    (fun y hy => (first_derivative hy.1 (hy.2.trans tu)).continuousAt.continuousWithinAt)
    (fun y hy => first_derivative hy.1.le (hy.2.le.trans tu))
  obtain ⟨y,hy,f⟩ := exists_hasDerivAt_eq_slope remD (fun u => 16*u^2/(1-4*u^2)) hx.1
    (fun u hu => (second_derivative hu.1 (hu.2.trans (hx.2.le.trans tu))).continuousAt.continuousWithinAt)
    (fun u hu => second_derivative hu.1.le (hu.2.le.trans (hx.2.le.trans tu)))
  rw [z,sub_zero,sub_zero,eq_div_iff h.ne'] at e
  rw [d,sub_zero,sub_zero,eq_div_iff hx.1.ne'] at f
  rw [←e,←f]
  have y0 := hy.1
  have yt := hy.2.trans hx.2
  have den : 1/2 ≤ 1-4*y^2 := by nlinarith
  have a : 0 < 1-4*y^2 := by linarith
  have b : 16*y^2/(1-4*y^2) ≤ 32*t^2 := by
    rw [div_le_iff₀ a]
    nlinarith [mul_le_mul_of_nonneg_left den (sq_nonneg t)]
  constructor
  · have := hx.1; positivity
  calc
    _ ≤ 32*t^2*t*t := mul_le_mul_of_nonneg_right
      (mul_le_mul b hx.2.le hx.1.le (by positivity)) tp
    _ = _ := by ring
end InfoAudit
