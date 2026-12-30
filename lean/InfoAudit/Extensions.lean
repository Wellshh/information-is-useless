import InfoAudit.Attainment

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

theorem raw_gap (F : ℝ → ℝ) {b m p : ℝ} (h : sym F p=b-m*p) :
    gap F p=b-m*p-(F 0+F 1)/2+((F 0+F 1)/2-F (1/2))*bits p := by
  unfold gap erase
  rw [h];ring

theorem biased_chord {ι : Type} [Fintype ι] (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i=1) {prior l u : ℝ} (hm : avg w q=prior)
    (l0 : 0 ≤ l) (u1 : u ≤ 1) (lu : l < u) (supp : ∀ i, 0 < w i → q i ∈ Icc l u) :
    bits prior-avg w (fun i => bits (q i)) ≤
      bits prior-line (bits l) (bits u) ((u-prior)/(u-l)) := by
  have h : avg w (fun i => (u-q i)*bits l+(q i-l)*bits u)
      ≤ avg w (fun i => (u-l)*bits (q i)) :=
    avg_mono hw (fun i hi => chord l0 u1 lu (supp i hi).1 (supp i hi).2)
  have a : ∀ i, w i*((u-q i)*bits l+(q i-l)*bits u)=
      w i*(u*bits l-l*bits u)+(w i*q i)*(bits u-bits l) := by intro i;ring
  have b : ∀ i, w i*((u-l)*bits (q i))=(u-l)*(w i*bits (q i)) := by intro i;ring
  unfold avg at hm h
  simp_rw [a,b] at h
  rw [sum_add_distrib,←sum_mul,←sum_mul,←mul_sum,hm,h1] at h
  have d := sub_pos.mpr lu
  unfold avg line
  field_simp
  linarith

theorem biased_endpoints {prior l u : ℝ} (lu : l < u) (h : prior ∈ Icc l u) :
    (u-prior)/(u-l) ∈ Icc (0:ℝ) 1 ∧ line l u ((u-prior)/(u-l))=prior := by
  have d := sub_pos.mpr lu
  exact ⟨⟨div_nonneg (sub_nonneg.mpr h.2) d.le,
    (div_le_iff₀ d).2 (by linarith [h.1])⟩,by unfold line;field_simp;ring⟩

theorem biased_bsc (prior p : ℝ) :
    bits (line (1-p) p prior)-line (bits (1-p)) (bits p) prior=
    bits (p+prior*(1-2*p))-bits p := by
  rw [bits_symm,show line (1-p) p prior=p+prior*(1-2*p) by unfold line;ring]
  unfold line;ring

theorem biased_bec (prior e : ℝ) :
    bits prior-(e*bits prior+(1-e)*line (bits 1) (bits 0) prior)=(1-e)*bits prior := by
  have h : bits 1=0 := by simpa [bits_zero] using bits_symm 0
  rw [h,bits_zero];unfold line;ring

theorem symmetric_opt (F : ℝ → ℝ) (hf : Continuous F) :
    ∃ B : ℝ → ℝ, (∀ r ∈ Icc (0:ℝ) 1, mixes F r (B r)) ∧
      (∀ r v, mixes F r v → v ≤ B r) ∧ ConcaveOn ℝ (Icc (0:ℝ) 1) B ∧
      (∀ p ∈ Icc (0:ℝ) 1, sym F p ≤ B (1-bits p)) ∧
      (∀ G : ℝ → ℝ, ConcaveOn ℝ (Icc (0:ℝ) 1) G →
      (∀ p ∈ Icc (0:ℝ) 1, sym F p ≤ G (1-bits p)) →
      ∀ r ∈ Icc (0:ℝ) 1, B r ≤ G r) := by
  obtain ⟨B,att,ub⟩ := best_boundary F hf
  exact ⟨B,att,ub,least_concave F B att ub⟩

theorem symmetric_suffices {ι : Type} [Fintype ι] (P : Law ι) (F : ℝ → ℝ)
    (hs : ∀ q ∈ Icc (0:ℝ) 1, F (1-q)=F q) :
    mixes F (info P) (avg P.w (fun i => F (P.q i))) := by
  refine ⟨ι,inferInstance,P.w,P.q,P.nn,P.unit,P.valid,?_,?_⟩
  · unfold info avg
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,P.unit]
  · apply sum_congr rfl
    intro i _
    dsimp [sym]
    rw [hs _ (P.valid i)]
    ring

theorem price_bound {F : ℝ → ℝ} {r v U ρ R : ℝ} (h : mixes F r v)
    (rp : 0 ≤ ρ) (feas : r ≤ R)
    (major : ∀ p ∈ Icc (0:ℝ) 1, sym F p-ρ*(1-bits p) ≤ U) :
    v ≤ U+ρ*R := by
  obtain ⟨I,inst,w,p,hw,h1,hp,he,hv⟩ := h
  have z := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (major _ (hp i)) (hw i)
  have e : ∀ i, w i*(sym F (p i)-ρ*(1-bits (p i)))=
    w i*sym F (p i)-ρ*(w i*(1-bits (p i))) := by intro i;ring
  simp_rw [e] at z
  rw [sum_sub_distrib,←mul_sum,←sum_mul,h1] at z
  unfold avg at he hv
  rw [he,hv] at z
  linarith [mul_le_mul_of_nonneg_left feas rp]

end InfoAudit
