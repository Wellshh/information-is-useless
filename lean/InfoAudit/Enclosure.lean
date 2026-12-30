import InfoAudit.Isolation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace InfoAudit.Search
open Finset Real Filter Topology
set_option maxHeartbeats 1600000

/-- Rational interval for log x, for 0<x≤1. Other positive values use log(1/x). -/
def centerQ (x : ℚ) (n : ℕ) : ℚ :=
  -∑ i ∈ Finset.range n, (1-x)^(i+1)/((i:ℚ)+1)
def radiusQ (x : ℚ) (n : ℕ) : ℚ := (1-x)^(n+1)/x
def logBox (x : ℚ) (n : ℕ) : ℚ × ℚ :=
  (centerQ x n-radiusQ x n,centerQ x n+radiusQ x n)

theorem log_cert (x : ℚ) (hp : 0 < x) (hu : x ≤ 1) (n : ℕ) :
    Real.log x ∈ Set.Icc ((logBox x n).1:ℝ) ((logBox x n).2:ℝ) := by
  have a : 0 < (x:ℝ) := by exact_mod_cast hp
  have b : (x:ℝ) ≤ 1 := by exact_mod_cast hu
  have c := sub_nonneg.mpr b
  have h := Real.abs_log_sub_add_sum_range_le (x:=1-(x:ℝ)) (by rw [abs_of_nonneg c];linarith) n
  rw [sub_sub_cancel,abs_of_nonneg c,sub_sub_cancel,abs_le] at h
  unfold logBox centerQ radiusQ
  simp only [Set.mem_Icc]
  push_cast
  constructor <;> linarith [h.1,h.2]

theorem log_width (x : ℚ) (hp : 0 < x) (hu : x ≤ 1) :
    Tendsto (fun n => ((logBox x n).2:ℝ)-((logBox x n).1:ℝ)) atTop (𝓝 0) := by
  have a : 0 < (x:ℝ) := by exact_mod_cast hp
  have b : (x:ℝ) ≤ 1 := by exact_mod_cast hu
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr b)
    (by linarith : 1-(x:ℝ)<1)
  have z : Tendsto (fun n : ℕ => 2*((1-(x:ℝ))^(n+1)/x)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (((h.comp (tendsto_add_atTop_nat 1)).div_const (x:ℝ)).const_mul 2)
  apply z.congr'
  filter_upwards with n
  simp only [logBox,radiusQ]
  push_cast
  ring

/-- Precision-adaptive sign tests terminate for a strict quantity; at zero
    a fixed cap must be allowed to return 'undecided'. -/
theorem sign_eventually {lo hi : ℕ → ℝ} {x : ℝ}
    (inc : ∀ n, lo n ≤ x ∧ x ≤ hi n)
    (shrink : Tendsto (fun n => hi n-lo n) atTop (𝓝 0)) (ne : x≠0) :
    ∀ᶠ n in atTop, (0 < lo n ∧ 0 < x) ∨ (hi n < 0 ∧ x < 0) := by
  filter_upwards [shrink.eventually (gt_mem_nhds (abs_pos.mpr ne))] with n hn
  obtain ⟨a,b⟩ := inc n
  rcases lt_or_gt_of_ne ne with h|h
  · rw [abs_of_neg h] at hn; exact Or.inr ⟨by linarith,h⟩
  · rw [abs_of_pos h] at hn; exact Or.inl ⟨by linarith,h⟩

def roundDown (x : ℚ) (d : ℕ) : ℚ := (⌊x*d⌋:ℚ)/d
def roundUp (x : ℚ) (d : ℕ) : ℚ := -roundDown (-x) d

theorem rounding (x : ℚ) {d : ℕ} (hd : 0 < d) :
    roundDown x d ≤ x ∧ x ≤ roundUp x d ∧
    x-roundDown x d < 1/(d:ℚ) ∧ roundUp x d-x < 1/(d:ℚ) := by
  have p : (0:ℚ) < d := by positivity
  have h (y : ℚ) : roundDown y d ≤ y ∧ y-roundDown y d < 1/(d:ℚ) := by
    unfold roundDown
    constructor
    · exact (div_le_iff₀ p).mpr (Int.floor_le _)
    · rw [lt_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne']
      linarith [Int.lt_floor_add_one (y*d)]
  unfold roundUp
  exact ⟨(h x).1,by linarith [(h (-x)).1],(h x).2,by linarith [(h (-x)).2]⟩

theorem isolate_tolerance (a z ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (z-a)/2^n < ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)
  have t := (h.const_mul (z-a))
  simp only [inv_pow,mul_zero] at t
  simp only [div_eq_mul_inv]
  exact t.eventually (gt_mem_nhds hp)
end InfoAudit.Search
