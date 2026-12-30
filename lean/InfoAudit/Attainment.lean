import InfoAudit.Hull

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

abbrev UnitR := ↥(Icc (0:ℝ) 1)
abbrev Params := UnitR × UnitR × UnitR
def mixRate (x : Params) :=
  line (1-bits x.1) (1-bits x.2.1) x.2.2
def mixVal (F : ℝ → ℝ) (x : Params) := line (sym F x.1) (sym F x.2.1) x.2.2

theorem params_mix (F : ℝ → ℝ) (x : Params) : mixes F (mixRate x) (mixVal F x) := by
  have z := join_mix (one_mix F x.1.property) (one_mix F x.2.1.property)
    x.2.2.property.1 (sub_nonneg.mpr x.2.2.property.2) (by ring)
  exact z

theorem exist_best_mix (F : ℝ → ℝ) (hf : Continuous F) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ v, mixes F r v ∧ ∀ y, mixes F r y → y ≤ v := by
  have c : Continuous mixRate := by unfold mixRate line bits;fun_prop
  have d : Continuous (mixVal F) := by unfold mixVal line sym;fun_prop
  have closed : IsClosed {x : Params | mixRate x=r} := isClosed_eq c continuous_const
  let xx : Params := (⟨0,by norm_num⟩,⟨1/2,by norm_num⟩,⟨r,hr⟩)
  have ex : {x : Params | mixRate x=r}.Nonempty := by
    refine ⟨xx,?_⟩
    change line (1-bits 0) (1-bits (1/2)) r = r
    rw [bits_zero,bits_half]
    unfold line;ring
  obtain ⟨x,hx,best⟩ := closed.isCompact.exists_isMaxOn ex d.continuousOn
  change mixRate x=r at hx
  refine ⟨mixVal F x,hx ▸ params_mix F x,?_⟩
  rintro y ⟨I,inst,w,p,hw,h1,hp,he,hv⟩
  obtain ⟨i,j,t,ht,e,h⟩ := two_rates w (fun i => 1-bits (p i))
    (fun i => sym F (p i)) hw h1
  let z : Params := (⟨p i,hp i⟩,⟨p j,hp j⟩,⟨t,ht⟩)
  have hz : mixRate z=r := e.trans he
  exact hv.ge.trans (h.trans (best (show z ∈ {x | mixRate x=r} from hz)))

theorem best_boundary (F : ℝ → ℝ) (hf : Continuous F) :
    ∃ B : ℝ → ℝ, (∀ r ∈ Icc (0:ℝ) 1, mixes F r (B r)) ∧
      (∀ r v, mixes F r v → v ≤ B r) := by
  choose f h using fun r : UnitR => exist_best_mix F hf r.property
  classical
  let B := fun r : ℝ => if e : r ∈ Icc (0:ℝ) 1 then f ⟨r,e⟩ else 0
  refine ⟨B,?_,?_⟩
  · intro r hr
    simp only [B,dif_pos hr]
    exact (h ⟨r,hr⟩).1
  intro r v hm
  have hr : r ∈ Icc (0:ℝ) 1 := by
    obtain ⟨I,inst,w,p,hw,h1,hp,he,_⟩ := hm
    rw [←he]
    exact ⟨sum_nonneg fun i _ => mul_nonneg (hw i) (rate_unit (hp i)).1,
      (sum_le_sum (s:=univ) fun i _ => mul_le_of_le_one_right (hw i) (rate_unit (hp i)).2).trans h1.le⟩
  simp only [B,dif_pos hr]
  exact (h ⟨r,hr⟩).2 v hm

theorem budget_fill (F : ℝ → ℝ) (top : ∀ p ∈ Icc (0:ℝ) 1, sym F p ≤ sym F 0)
    {r R v : ℝ} (hr : r ≤ R) (hR : R ≤ 1) (h : mixes F r v) :
    ∃ y, mixes F R y ∧ v ≤ y := by
  rcases hr.eq_or_lt with e|e
  · exact ⟨v,e ▸ h,le_rfl⟩
  have hi : v ≤ sym F 0 := by
    obtain ⟨I,inst,w,p,hw,h1,hp,_,hv⟩ := h
    rw [←hv,←avg_const w h1 (sym F 0)]
    exact avg_mono hw fun i _ => top _ (hp i)
  let a := (1-R)/(1-r)
  have d : 0 < 1-r := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) d.le
  have b : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_iff₀ d).2 (by linarith))
  have z := join_mix h (one_mix F (p:=0) (by norm_num)) ha b (by ring)
  rw [bits_zero,show a*r+(1-a)*(1-0)=R by unfold a;field_simp;ring] at z
  exact ⟨_,z,by linarith [mul_nonneg b (sub_nonneg.mpr hi)]⟩

end InfoAudit
