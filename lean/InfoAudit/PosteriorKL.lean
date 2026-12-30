import InfoAudit.BinaryKL
noncomputable section
namespace InfoAudit.Binary
open Finset
set_option maxHeartbeats 1800000

open MeasureTheory InformationTheory Set Filter Real
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem joint_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hq : Measurable q) (unit : ∀ x, q x ∈ Icc (0:ℝ) 1) :
    IsFiniteMeasure (joint μ q) :=
  isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
    (ratio_meas hq).aestronglyMeasurable
    (ae_of_all _ fun z => (ratio_unit unit z).1)).mpr
    (comp_int _ _ id (ratio_meas hq) continuous_id (ratio_unit unit)))

theorem rectangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hq : Measurable q) (unit : ∀ x, q x ∈ Icc (0:ℝ) 1)
    {s : Set Ω} (hs : MeasurableSet s) {t : Set Bool} (ht : MeasurableSet t) :
    (joint μ q).real (s ×ˢ t)=∫ y in s, t.indicator (fun _ => q y) true+
        t.indicator (fun _ => 1-q y) false ∂μ := by
  let D := ratio q
  have hi : Integrable D (μ.prod fair) := comp_int _ _ id (ratio_meas hq)
    continuous_id (ratio_unit unit)
  have e : (joint μ q).real (s ×ˢ t) = ∫ z, (s ×ˢ t).indicator D z ∂μ.prod fair := by
    rw [←integral_indicator_one (hs.prod ht)]
    unfold joint densityLaw
    rw [integral_withDensity_eq_integral_toReal_smul (ratio_meas hq).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (ratio_unit unit z).1]
    by_cases h : z ∈ s ×ˢ t <;> simp [h,D]
  rw [e,integral_prod _ (hi.indicator (hs.prod ht)),←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with y
  rw [fair_avg]
  by_cases a : y ∈ s <;> by_cases b : true ∈ t <;> by_cases c : false ∈ t <;>
    simp [Set.indicator,D,ratio,a,b,c] ; ring

theorem posterior_model (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hq : Measurable q) (unit : ∀ x, q x ∈ Icc (0:ℝ) 1)
    (mean : ∫ y, q y ∂μ = 1/2) :
    IsProbabilityMeasure (joint μ q) ∧
    (∀ s : Set Ω, MeasurableSet s →
      (joint μ q).real (s ×ˢ Set.univ)=μ.real s ∧
      (joint μ q).real (s ×ˢ {true})=∫ y in s, q y ∂μ) ∧
    (joint μ q).real (Set.univ ×ˢ {true})=1/2 ∧
    (joint μ q).real (Set.univ ×ˢ {false})=1/2 ∧
    klDiv (joint μ q) (μ.prod fair) ≠ ∞ ∧
    (klDiv (joint μ q) (μ.prod fair)).toReal/log 2=1-∫ x, bits (q x) ∂μ := by
  haveI := joint_finite μ hq unit
  have marg (s : Set Ω) (hs : MeasurableSet s) :
      (joint μ q).real (s ×ˢ Set.univ)=μ.real s := by
    rw [rectangle μ hq unit hs MeasurableSet.univ]
    simp
  have cond (s : Set Ω) (hs : MeasurableSet s) :
      (joint μ q).real (s ×ˢ {true})=∫ y in s, q y ∂μ := by
    rw [rectangle μ hq unit hs (measurableSet_singleton true)]
    simp
  refine ⟨⟨?_⟩,fun s hs => ⟨marg s hs,cond s hs⟩,?_,?_,kl_bits μ q hq unit⟩
  · have h := marg Set.univ MeasurableSet.univ
    rw [show (Set.univ : Set Ω) ×ˢ (Set.univ : Set Bool)=Set.univ by ext; simp] at h
    simp [measureReal_def] at h
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    simpa using h
  · rw [cond _ MeasurableSet.univ,setIntegral_univ,mean]
  · have hi : Integrable q μ := comp_int μ q id hq continuous_id
      (fun x => ⟨(unit x).1,by linarith [(unit x).2]⟩)
    rw [rectangle μ hq unit MeasurableSet.univ (measurableSet_singleton false),setIntegral_univ]
    simp only [indicator_of_notMem (by simp : true ∉ ({false}:Set Bool)),
      indicator_of_mem (by simp : false ∈ ({false}:Set Bool)),zero_add]
    rw [integral_sub (integrable_const _) hi,mean]
    norm_num

end InfoAudit.Binary
