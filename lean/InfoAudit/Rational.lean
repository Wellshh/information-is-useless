import InfoAudit.Reversal
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

/- Rationals are supplied as cleared denominators to avoid lossy conversion. -/
theorem half_not_integral : ¬ IsIntegral ℤ (1/2:ℝ) := by
  intro h
  have a : IsIntegral ℤ (1/2:ℚ) :=
    IsIntegral.tower_bot_of_field (B:=ℝ) (by simpa using h)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp a
  have e : (m:ℚ) = 1/2 := by simpa using hm
  have f : m*2 = (1:ℤ) := by exact_mod_cast (show (m:ℚ)*2=1 by linarith)
  omega

theorem no_power_contact {x y : ℝ} {n i j : ℕ} (hn : 0 < n) (hi : 0 < i)
    (hx : x^n=2^i) (hy : y^n=2^j) : x*(y-1) ≠ 1 := by
  intro eq
  have two : IsIntegral ℤ (2:ℝ) := by
    rw [show (2:ℝ) = 1+1 by norm_num]
    exact isIntegral_one.add isIntegral_one
  have iy : IsIntegral ℤ y := IsIntegral.of_pow hn (hy.symm ▸ two.pow j)
  have h : (2:ℝ)^i*(y-1)^n=1 := by rw [←hx,←mul_pow,eq,one_pow]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [pow_succ] at h
  have e : (1/2:ℝ)=2^k*(y-1)^n := by linarith
  exact half_not_integral (e.symm ▸ (two.pow k).mul ((iy.sub isIntegral_one).pow n))

theorem no_stationary_contact {r s : ℝ} {n i j : ℕ} (hn : 0 < n) (hi : 0 < i)
    (hr : n*r=i) (hs : n*s=j) :
    log (1+exp (-r*log 2))/log 2 ≠ s := by
  intro eq
  have l2 : 0 < log 2 := Real.log_pos (by norm_num)
  have pow2 : ∀ (u : ℝ) (k : ℕ), (n:ℝ)*u=k → exp (u*log 2)^n=2^k := by
    intro u k h
    rw [← Real.exp_nat_mul,← mul_assoc,h,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  apply no_power_contact hn hi (pow2 r i hr) (pow2 s j hs)
  rw [← (div_eq_iff l2.ne').mp eq,Real.exp_log (by positivity)]
  rw [neg_mul,Real.exp_neg,add_sub_cancel_left,mul_inv_cancel₀ (Real.exp_pos _).ne']

theorem no_rational_entropy (k j n d a : ℕ) (hk : 0 < k) (hj : k < j)
    (hn : n=k+j) (hd : 0 < d) (co : Nat.Coprime k j) :
    (d:ℝ)*bits (k/n) ≠ a := by
  intro h
  have j0 : 0 < j := by omega
  have n0 : 0 < n := by omega
  have b := integer_bridge k j n 0 hk j0 hn
  simp only [pow_zero,mul_one,Nat.cast_zero,sub_zero] at b
  have eq : ((n^n)^d:ℕ)=(k^k*j^j)^d*2^(n*a) := by
    have eqR : (((n^n)^d : ℕ) : ℝ) = ↑((k^k*j^j)^d*2^(n*a) : ℕ) := by
      rw [Nat.cast_mul,Nat.cast_pow (n^n),Nat.cast_pow (k^k*j^j),Nat.cast_pow 2,Nat.cast_ofNat]
      apply Real.log_injOn_pos (by exact show (0:ℝ)< _ by positivity)
        (by exact show (0:ℝ)< _ by positivity)
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
        Nat.cast_mul n a]
      have e := congrArg (fun t : ℝ => (d:ℝ)*t) b
      have f := congrArg (fun t : ℝ => (n:ℝ)*t*log 2) h
      dsimp at e f
      linarith
    exact_mod_cast eqR
  have c : Nat.Coprime j n := by rw [hn,Nat.coprime_add_self_right]; exact co.symm
  have dv : j ∣ (n^n)^d := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_right
      (dvd_pow_self j j0.ne') _) hd.ne') _
  have u := ((c.pow_right n).pow_right d).eq_one_of_dvd dv
  omega

end InfoAudit
