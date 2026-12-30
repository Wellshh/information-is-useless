import InfoAudit.Concrete

import Mathlib.MeasureTheory.Integral.Bochner.Basic
noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Ω → ℝ}

theorem posterior_densities (iq : Integrable Q μ) (mean : ∫ x, Q x ∂μ = 1/2)
    (unit : ∀ᵐ x ∂μ, Q x ∈ Icc (0:ℝ) 1) :
    (∫ x, 2*Q x ∂μ)=1 ∧ (∫ x, 2*(1-Q x) ∂μ)=1 ∧
    ∀ᵐ x ∂μ, 0 ≤ 2*Q x ∧ 0 ≤ 2*(1-Q x) ∧ (2*Q x+2*(1-Q x))/2 = 1 ∧
      2*Q x/(2*Q x+2*(1-Q x))=Q x := by
  refine ⟨?_,?_,?_⟩
  · rw [integral_const_mul,mean];norm_num
  · rw [integral_const_mul,integral_sub (integrable_const _) iq,mean]
    simp;ring
  filter_upwards [unit] with x hx
  refine ⟨by linarith [hx.1],by linarith [hx.2],by ring,?_⟩
  rw [show 2*Q x+2*(1-Q x)=2 by ring];ring

theorem integral_line (iq : Integrable Q μ) (mean : ∫ x, Q x ∂μ = 1/2)
    (a b : ℝ) : ∫ x, line a b (Q x) ∂μ = line a b (1/2) := by
  unfold line
  erw [integral_add (iq.mul_const a) (((integrable_const (1:ℝ)).sub iq).mul_const b),
    integral_mul_const,integral_mul_const,integral_sub (integrable_const (1:ℝ)) iq,mean]
  simp

theorem general_zero_gain (iq : Integrable Q μ) (mean : ∫ x, Q x ∂μ = 1/2)
    (F : ℝ → ℝ) (iF : Integrable (fun x => F (Q x)) μ) (a b : ℝ)
    (prior : line a b (1/2)=F (1/2)) (dom : ∀ᵐ x ∂μ, line a b (Q x) ≤ F (Q x)) :
    (∫ x, F (Q x) ∂μ) = F (1/2) ↔ ∀ᵐ x ∂μ, F (Q x)=line a b (Q x) := by
  have il : Integrable (fun x => line a b (Q x)) μ :=
    (iq.mul_const a).add (((integrable_const 1).sub iq).mul_const b)
  have z : 0 ≤ᵐ[μ] (fun x => F (Q x)-line a b (Q x)) := by
    filter_upwards [dom] with x hx using sub_nonneg.mpr hx
  have eq := integral_eq_zero_iff_of_nonneg_ae z (iF.sub il)
  rw [integral_sub iF il,integral_line iq mean,prior,sub_eq_zero] at eq
  simpa only [EventuallyEq,Pi.zero_apply,sub_eq_zero] using eq

theorem general_threshold (iq : Integrable Q μ) (mean : ∫ x, Q x ∂μ = 1/2)
    (ih : Integrable (fun x => bits (Q x)) μ)
    {l u : ℝ} (l0 : 0 ≤ l) (u1 : u ≤ 1) (lu : l < u)
    (supp : ∀ᵐ x ∂μ, Q x ∈ Icc l u) :
    1-(∫ x, bits (Q x) ∂μ) ≤ cap l u := by
  have d : 0 < u-l := by linarith
  have h := integral_mono_ae
    ((((integrable_const u).sub iq).mul_const (bits l)).add
      ((iq.sub (integrable_const l)).mul_const (bits u)))
    (ih.const_mul (u-l)) (by
      filter_upwards [supp] with x hx using chord l0 u1 lu hx.1 hx.2)
  simp only [Pi.add_apply,Pi.sub_apply] at h
  erw [integral_add (((integrable_const u).sub iq).mul_const (bits l))
    ((iq.sub (integrable_const l)).mul_const (bits u)),integral_mul_const,
    integral_mul_const,integral_const_mul,integral_sub (integrable_const u) iq,
    integral_sub iq (integrable_const l),mean] at h
  simp [integral_const] at h
  unfold cap line weight
  field_simp
  linarith

/-- Bayes risk on an arbitrary prior-optimal cell. Equality in the chord
    forces all posterior mass onto its two endpoints. -/
theorem endpoints_only (iq : Integrable Q μ) (mean : ∫ x, Q x ∂μ = 1/2)
    (ih : Integrable (fun x => bits (Q x)) μ)
    {l u : ℝ} (l0 : 0 ≤ l) (u1 : u ≤ 1) (lu : l < u)
    (supp : ∀ᵐ x ∂μ, Q x ∈ Icc l u)
    (eq : 1-(∫ x, bits (Q x) ∂μ) = cap l u) :
    ∀ᵐ x ∂μ, Q x=l ∨ Q x=u := by
  let D := fun x => (u-l)*bits (Q x)-((u-Q x)*bits l+(Q x-l)*bits u)
  have d : 0 < u-l := by linarith
  have hn : 0 ≤ᵐ[μ] D := by
    filter_upwards [supp] with x hx using sub_nonneg.mpr (chord l0 u1 lu hx.1 hx.2)
  have il := ((integrable_const u).sub iq).mul_const (bits l)
  have iu := (iq.sub (integrable_const l)).mul_const (bits u)
  have hz : (∫ x, D x ∂μ) = 0 := by
    unfold D
    erw [integral_sub (ih.const_mul (u-l)) (il.add iu),integral_add il iu,
      integral_mul_const,integral_mul_const,integral_const_mul,
      integral_sub (integrable_const u) iq,integral_sub iq (integrable_const l),mean]
    simp [integral_const]
    unfold cap line weight at eq
    field_simp at eq
    linarith
  have ae := (integral_eq_zero_iff_of_nonneg_ae hn ((ih.const_mul _).sub (il.add iu))).mp hz
  filter_upwards [supp,ae] with x hx he
  change D x = 0 at he
  unfold D at he
  by_contra! no
  have a := lt_of_le_of_ne hx.1 no.1.symm
  have b := lt_of_le_of_ne hx.2 no.2
  have hs := Ordered.bitsChordStrict realLog l u (Q x) l0 u1 a b
  simp only [bits_real] at hs
  linarith

end InfoAudit
