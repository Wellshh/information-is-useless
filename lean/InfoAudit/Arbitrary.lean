import InfoAudit.RateDistortion

import Mathlib.Analysis.Convex.Integral
noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

open MeasureTheory Filter
variable {Ω A : Type} [MeasurableSpace Ω] [Fintype A] [LinearOrder A]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Measurable tie breaking, including actions optimal only at a breakpoint. -/
theorem cells (D : A → Set Ω) (dm : ∀ a, MeasurableSet (D a)) (all : ∀ x, ∃ a, x ∈ D a) :
    ∃ s : A → Set Ω, (∀ a, MeasurableSet (s a)) ∧ (∀ a, s a ⊆ D a) ∧
      (∀ ⦃a b⦄, a ≠ b → Disjoint (s a) (s b)) ∧ (⋃ a, s a) = Set.univ := by
  classical
  let s := fun a => D a \ ⋃ b : ↥(Iio a), D b
  refine ⟨s,fun a => (dm a).diff (MeasurableSet.iUnion fun b => dm b),
    fun a => Set.diff_subset,?_,?_⟩
  · intro a b ne
    apply Set.disjoint_left.mpr
    intro x ha hb
    rcases lt_or_gt_of_ne ne with h|h
    · exact hb.2 (Set.mem_iUnion.mpr ⟨⟨a,h⟩,ha.1⟩)
    · exact ha.2 (Set.mem_iUnion.mpr ⟨⟨b,h⟩,hb.1⟩)
  · apply Set.eq_univ_of_forall
    intro x
    let T := univ.filter (fun a => x ∈ D a)
    obtain ⟨a,ha⟩ := all x
    have hn : T.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    refine Set.mem_iUnion.mpr ⟨T.min' hn,(mem_filter.mp (T.min'_mem hn)).2,?_⟩
    intro hx
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hx
    exact (not_le_of_gt b.property) (T.min'_le b (mem_filter.mpr ⟨mem_univ _,hb⟩))

theorem decision_compression (F : ℝ → ℝ) (u v : A → ℝ)
    (attain : ∀ q ∈ Icc (0:ℝ) 1, ∃ a, line (u a) (v a) q=F q)
    (Q : Ω → ℝ) (unit : ∀ x, Q x ∈ Icc (0:ℝ) 1) (iq : Integrable Q μ)
    (mean : (∫ x, Q x ∂μ) = 1/2) (ih : Integrable (fun x => binEntropy (Q x)) μ)
    (iF : Integrable (fun x => F (Q x)) μ)
    (meas : ∀ a, MeasurableSet {x | line (u a) (v a) (Q x)=F (Q x)}) :
    ∃ P : Law A, info P ≤ 1-(∫ x, bits (Q x) ∂μ) ∧
      payoff u v P = ∫ x, F (Q x) ∂μ := by
  obtain ⟨s,hs,sub,dis,cover⟩ := cells _ meas (fun x => attain _ (unit x))
  have sums (f : Ω → ℝ) (h : Integrable f μ) :
      (∑ a, ∫ x in s a, f x ∂μ)=∫ x, f x ∂μ := by
    rw [←integral_iUnion_fintype hs dis (fun _ => h.integrableOn),cover,setIntegral_univ]
  let w := fun i => μ.real (s i)
  let q := fun i => ⨍ x in s i, Q x ∂μ
  have conserve (i : A) : w i*q i=∫ x in s i, Q x ∂μ :=
    measure_smul_setAverage Q (measure_ne_top μ (s i))
  have w1 : ∑ i, w i = 1 := by
    have h := sums (fun _ => 1) (integrable_const (1:ℝ))
    simpa [w] using h
  have vl (i : A) : q i ∈ Icc (0:ℝ) 1 := by
    by_cases z : μ (s i)=0
    · simp [q,setAverage_eq,measureReal_def,z]
    exact (convex_Icc (0:ℝ) 1).set_average_mem isClosed_Icc z (measure_ne_top _ _)
      (Eventually.of_forall unit) iq.integrableOn
  have wm : avg w q=1/2 := by
    unfold avg
    simp_rw [conserve]
    rw [sums Q iq,mean]
  let P : Law A := ⟨w,q,fun _ => measureReal_nonneg,w1,vl,wm⟩
  refine ⟨P,?_,?_⟩
  · have ib : Integrable (fun x => bits (Q x)) μ := ih.div_const _
    rw [←sums _ ib]
    apply sub_le_sub_left
    apply sum_le_sum
    intro i _
    change (∫ x in s i, bits (Q x) ∂μ) ≤ w i*bits (q i)
    unfold bits
    rw [integral_div,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
    by_cases z : μ (s i)=0
    · simp [w,measureReal_def,z,Measure.restrict_eq_zero.mpr z]
    have j := Real.strictConcave_binEntropy.concaveOn.le_map_set_average
      Real.binEntropy_continuous.continuousOn isClosed_Icc z (measure_ne_top _ _)
      (Eventually.of_forall unit) iq.integrableOn ih.integrableOn
    exact (measure_smul_setAverage (fun x => binEntropy (Q x)) (measure_ne_top μ (s i))).symm.le.trans
      (mul_le_mul_of_nonneg_left j measureReal_nonneg)
  · rw [←sums _ iF]
    apply sum_congr rfl
    intro i _
    have e : (∫ x in s i, F (Q x) ∂μ) =
        ∫ x in s i, line (u i) (v i) (Q x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=μ) (hs i)] with x hx
      exact Eq.symm (sub i hx)
    rw [e]
    change w i*line (u i) (v i) (q i) = _
    unfold line
    have t : Integrable Q (μ.restrict (s i)) := iq.integrableOn
    erw [integral_add (t.mul_const (u i)) (((integrable_const (1:ℝ)).sub t).mul_const (v i)),
      integral_mul_const,integral_mul_const,integral_sub (integrable_const (1:ℝ)) t,
      ← conserve i,integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
    unfold w
    ring


/-- One fixed optimal finite recommendation law bounds every measurable
    posterior experiment, regardless of the output space. -/
theorem arbitrary_frontier [Nonempty A] (F : ℝ → ℝ) (u v : A → ℝ)
    (hf : Continuous F) {R : ℝ} (hr : 0 ≤ R)
    (upper : ∀ a, ∀ q ∈ Icc (0:ℝ) 1, line (u a) (v a) q ≤ F q)
    (attain : ∀ q ∈ Icc (0:ℝ) 1, ∃ a, line (u a) (v a) q = F q) :
    ∃ P : Law A, info P ≤ R ∧
      (∀ T : Law A, info T ≤ R → distortion u v P ≤ distortion u v T) ∧
      avg P.w (fun i => F (P.q i)) = 1-distortion u v P ∧
      ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
        (q : Y → ℝ), Measurable q → (∀ y, q y ∈ Icc (0:ℝ) 1) →
        Integrable q ν → (∫ y, q y ∂ν)=1/2 →
        Integrable (fun y => binEntropy (q y)) ν →
        Integrable (fun y => F (q y)) ν →
        1-(∫ y, bits (q y) ∂ν) ≤ R →
        (∫ y, F (q y) ∂ν) ≤ 1-distortion u v P := by
  obtain ⟨P,pr,opt,eq,_⟩ := decision_frontier F u v hr upper attain
  refine ⟨P,pr,opt,eq,?_⟩
  intro Y m ν i q hq unit iq mean ih iF budget
  have ms (a : A) : MeasurableSet {y | line (u a) (v a) (q y)=F (q y)} := by
    have c : Continuous (line (u a) (v a)) := by unfold line;fun_prop
    exact measurableSet_eq_fun (c.measurable.comp hq) (hf.measurable.comp hq)
  obtain ⟨T,tr,tv⟩ := decision_compression F u v attain q unit iq mean ih iF ms
  rw [←tv,complement]
  exact sub_le_sub_left (opt T (tr.trans budget)) _

end InfoAudit
