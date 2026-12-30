import InfoAudit.Price
import InfoAudit.BinaryKL
noncomputable section
namespace InfoAudit
open Finset
set_option maxHeartbeats 1800000

open MeasureTheory Filter Set
def foldP (p : ℝ) := min p (1-p)
theorem fold_cont : Continuous foldP := by unfold foldP;fun_prop

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
/-- Equality in distribution tested on all measurable events. -/
def SymmetricLaw (ν : Measure ℝ) := ν.map (fun p => 1-p)=ν

omit [IsProbabilityMeasure ν] in
theorem pair_integral (hs : SymmetricLaw ν) (f : ℝ → ℝ)
    (mf : Measurable f) (hf : Integrable f ν) :
    (∫ p, f p ∂ν)=∫ p, sym f p ∂ν := by
  have m : Measurable (fun p : ℝ => 1-p) := by fun_prop
  have h : Integrable f (ν.map (fun p => 1-p)) := by rw [show _=ν from hs];exact hf
  have e := integral_map m.aemeasurable (mf.aestronglyMeasurable (μ:=ν.map (fun p => 1-p)))
  rw [show ν.map (fun p => 1-p)=ν from hs] at e
  have i : Integrable (fun p => f (1-p)) ν := h.comp_measurable m
  unfold sym
  rw [integral_div,integral_add hf i,←e];ring

theorem fold_pair (f : ℝ → ℝ) (p : ℝ) : sym f (foldP p)=sym f p := by
  unfold foldP sym
  rcases le_total p (1-p) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,sub_sub_cancel,add_comm]

omit [IsProbabilityMeasure ν] in
theorem continuous_pairs (hs : SymmetricLaw ν) (unit : ∀ᵐ p ∂ν, p ∈ Icc (0:ℝ) 1) :
    (∀ᵐ p ∂ν.map foldP, p ∈ Icc (0:ℝ) (1/2)) ∧
    (∀ f : ℝ → ℝ, Measurable f → Integrable f ν →
      (∫ p, f p ∂ν)=∫ t, (f t+f (1-t))/2 ∂ν.map foldP) := by
  constructor
  · apply (ae_map_iff fold_cont.measurable.aemeasurable measurableSet_Icc).mpr
    filter_upwards [unit] with p hp
    unfold foldP
    exact ⟨le_min hp.1 (sub_nonneg.mpr hp.2),min_le_iff.mpr (by
      rcases le_total p (1/2) with h|h
      · exact Or.inl h
      · exact Or.inr (by linarith))⟩
  intro f mf hf
  change _ = ∫ t, sym f t ∂ν.map foldP
  rw [pair_integral hs f mf hf,integral_map fold_cont.measurable.aemeasurable
    (show AEStronglyMeasurable (sym f) (ν.map foldP) by
      apply Measurable.aestronglyMeasurable
      unfold sym;fun_prop)]
  exact integral_congr_ae (ae_of_all _ (fun p => (fold_pair f p).symm))

theorem continuous_upper (hs : SymmetricLaw ν) (unit : ∀ᵐ p ∂ν, p ∈ Icc (0:ℝ) 1)
    (F : ℝ → ℝ) (hf : Continuous F) (fi : Integrable F ν) (bi : Integrable bits ν)
    (top : ∀ p ∈ Icc (0:ℝ) 1, sym F p ≤ sym F 0)
    {R : ℝ} (hr : R ∈ Ioo (0:ℝ) 1) (budget : 1-(∫ p, bits p ∂ν) ≤ R) :
    ∃ v, mixes F R v ∧ (∫ p, F p ∂ν) ≤ v := by
  obtain ⟨v,⟨att,_⟩,⟨⟨ρ,U,rp,maj,rfl⟩,_⟩,_⟩ := dual_equality F hf top hr
  refine ⟨_,att,?_⟩
  rw [pair_integral hs F hf.measurable fi]
  have m : Measurable (fun p : ℝ => 1-p) := by fun_prop
  have t : Integrable F (ν.map (fun p => 1-p)) := by rw [show _=ν from hs];exact fi
  have si : Integrable (sym F) ν := (fi.add (t.comp_measurable m)).div_const _
  have b : Integrable (fun p => 1-bits p) ν := (integrable_const _).sub bi
  have h := integral_mono_ae (si.sub (b.const_mul ρ)) (integrable_const U) (by
    filter_upwards [unit] with p hp using maj p hp)
  simp only [Pi.sub_apply] at h
  erw [integral_sub si (b.const_mul ρ),integral_const_mul,
    integral_sub (integrable_const (1:ℝ)) bi] at h
  simp [integral_const] at h
  linarith [mul_le_mul_of_nonneg_left budget rp]
end InfoAudit
