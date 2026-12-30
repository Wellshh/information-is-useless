import InfoAudit.General
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
namespace InfoAudit.Binary
open Finset
set_option maxHeartbeats 1800000

open MeasureTheory InformationTheory Set Filter Real
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem comp_int (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (g : ℝ → ℝ)
    (hf : Measurable f) (hg : Continuous g) (hf2 : ∀ x, f x ∈ Icc (0:ℝ) 2) :
    Integrable (fun x => g (f x)) μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 2) hg.continuousOn
  exact Integrable.of_bound (hg.measurable.comp hf).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC _ (hf2 x))

def densityLaw (μ : Measure Ω) (d : Ω → ℝ) := μ.withDensity (fun x => ENNReal.ofReal (d x))

theorem kl_integral (ν : Measure Ω) [IsProbabilityMeasure ν] (d : Ω → ℝ)
    (hd : Measurable d) (h2 : ∀ y, d y ∈ Icc (0:ℝ) 2) :
    klDiv (densityLaw ν d) ν ≠ ∞ ∧
    (klDiv (densityLaw ν d) ν).toReal = ∫ y, klFun (d y) ∂ν := by
  have hi := comp_int ν d id hd continuous_id h2
  haveI : IsFiniteMeasure (densityLaw ν d) := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hd.aestronglyMeasurable (ae_of_all _ fun x => (h2 x).1)).mpr hi)
  have ac : densityLaw ν d ≪ ν := withDensity_absolutelyContinuous _ _
  have e : (fun x => klFun (((densityLaw ν d).rnDeriv ν x).toReal)) =ᵐ[ν]
      (fun x => klFun (d x)) := by
    filter_upwards [Measure.rnDeriv_withDensity ν hd.ennreal_ofReal] with y hy
    unfold densityLaw
    rw [hy,ENNReal.toReal_ofReal (h2 y).1]
  have t := (comp_int ν d klFun hd continuous_klFun h2).congr e.symm
  exact ⟨klDiv_ne_top_iff.mpr ⟨ac,(integrable_klFun_rnDeriv_iff ac).mp t⟩,
    (toReal_klDiv_eq_integral_klFun ac).trans (integral_congr_ae e)⟩

def fair : Measure Bool :=
  (2:ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure fair where
  measure_univ := by
    simp only [fair,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply_of_mem
      (Set.mem_univ _),smul_eq_mul,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem fair_avg (f : Bool → ℝ) :
    (∫ b, f b ∂fair)=(f true+f false)/2 := by
  rw [fair,integral_smul_measure,integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)),integral_dirac,integral_dirac]
  simp [smul_eq_mul];ring

def ratio (q : Ω → ℝ) (z : Ω × Bool) := if z.2 then 2*q z.1 else 2*(1-q z.1)
def joint (μ : Measure Ω) (q : Ω → ℝ) := densityLaw (μ.prod fair) (ratio q)

theorem kl_atom_binary (p : ℝ) :
    (klFun (2*p)+klFun (2*(1-p)))/2 = log 2-binEntropy p := by
  have e (a : ℝ) : 2*a*log (2*a)=2*a*(log 2+log a) := by
    by_cases h : a=0
    · rw [h];ring
    rw [Real.log_mul (by norm_num) h]
  unfold klFun binEntropy
  rw [e,e,Real.log_inv,Real.log_inv];ring

theorem ratio_meas {q : Ω → ℝ} (hq : Measurable q) : Measurable (ratio q) := by
  unfold ratio
  apply Measurable.ite (measurable_snd (measurableSet_singleton true))
  · exact measurable_const.mul (hq.comp measurable_fst)
  · exact measurable_const.mul (measurable_const.sub (hq.comp measurable_fst))

omit [MeasurableSpace Ω] in
theorem ratio_unit {q : Ω → ℝ} (h : ∀ x, q x ∈ Icc (0:ℝ) 1) (z : Ω × Bool) :
    ratio q z ∈ Icc (0:ℝ) 2 := by
  unfold ratio
  split <;> constructor <;> linarith [(h z.1).1,(h z.1).2]

theorem kl_bits (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Ω → ℝ) (hq : Measurable q)
    (unit : ∀ x, q x ∈ Icc (0:ℝ) 1) :
    klDiv (joint μ q) (μ.prod fair) ≠ ∞ ∧
    (klDiv (joint μ q) (μ.prod fair)).toReal/log 2=1-∫ x, bits (q x) ∂μ := by
  obtain ⟨n,e⟩ := kl_integral (μ.prod fair) _ (ratio_meas hq) (ratio_unit unit)
  refine ⟨n,?_⟩
  have hi := comp_int (μ.prod fair) _ klFun (ratio_meas hq) continuous_klFun (ratio_unit unit)
  have hb := comp_int μ q binEntropy hq binEntropy_continuous
    (fun x => ⟨(unit x).1,by linarith [(unit x).2]⟩)
  have k (x : Ω) : (∫ b, klFun (ratio q (x,b)) ∂fair)=log 2-binEntropy (q x) := by
    rw [fair_avg];exact kl_atom_binary _
  unfold joint bits
  rw [e,integral_prod _ hi]
  simp_rw [k]
  rw [integral_sub (integrable_const _) hb,integral_div,sub_div]
  simp [div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

end InfoAudit.Binary
