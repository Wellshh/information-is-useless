import InfoAudit.Local
noncomputable section
namespace InfoAudit
open Finset
set_option maxHeartbeats 1800000

open Set Filter Topology
variable {A : Type} [Finite A]

def LongPiece (F : ℝ → ℝ) (a b : ℝ) :=
  ∃ l u : ℝ, 0 ≤ l ∧ l<u ∧ u ≤ 1 ∧ ∀ x ∈ Icc l u, F x=line a b x

theorem near_other {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 q, P x) :
    ∃ x ∈ Icc (0:ℝ) 1, x ≠ q ∧ P x := by
  obtain ⟨δ,d,ok⟩ := Metric.eventually_nhds_iff.mp h
  let t := min (δ/2) (1/4)
  have p : 0 < t := lt_min (by linarith) (by norm_num)
  have dt : t<δ := (min_le_left _ _).trans_lt (by linarith)
  have u : t ≤ 1/4 := min_le_right _ _
  rcases le_total q (1/2) with l|l
  · refine ⟨q+t,⟨by linarith [hq.1],by linarith⟩,by linarith,ok ?_⟩
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos p];exact dt
  · refine ⟨q-t,⟨by linarith,by linarith [hq.2]⟩,by linarith,ok ?_⟩
    rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos p];exact dt

theorem long_pieces_cover (F : ℝ → ℝ) (u v : A → ℝ) (cf : Continuous F)
    (upper : ∀ a, ∀ x ∈ Icc (0:ℝ) 1, line (u a) (v a) x ≤ F x)
    (att : ∀ x ∈ Icc (0:ℝ) 1, ∃ a, F x=line (u a) (v a) x)
    (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    ∃ a, LongPiece F (u a) (v a) ∧ F q=line (u a) (v a) q := by
  have near : ∀ᶠ x in 𝓝 q, ∀ a, F x=line (u a) (v a) x → F q=line (u a) (v a) q := by
    rw [Filter.eventually_all]
    intro a
    rcases (upper a q hq).eq_or_lt with e|e
    · exact Eventually.of_forall fun _ _ => e.symm
    have cl : Continuous (line (u a) (v a)) := by unfold line; fun_prop
    exact (cl.continuousAt.eventually_lt cf.continuousAt e).mono
      (fun _ lt h => False.elim (lt.ne h.symm))
  obtain ⟨y,hy,ne,m⟩ := near_other hq near
  obtain ⟨a,ay⟩ := att _ hy
  have aq := m a ay
  have join {l r : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
      (lr : l<r) (al : F l=line (u a) (v a) l) (ar : F r=line (u a) (v a) r) :
      LongPiece F (u a) (v a) := by
    refine ⟨l,r,hl.1,lr,hr.2,?_⟩
    intro x hx
    have ux : x ∈ Icc (0:ℝ) 1 := ⟨hl.1.trans hx.1,hx.2.trans hr.2⟩
    obtain ⟨b,eb⟩ := att x ux
    apply le_antisymm _ (upper _ _ ux)
    let t := (r-x)/(r-l)
    have d := sub_pos.mpr lr
    have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.2) d.le
    have t1 : t ≤ 1 := (div_le_iff₀ d).2 (by linarith [hx.1])
    have e : line l r t=x := by unfold line t;field_simp;ring
    have z := optimal_interval (a:=a) (u:=u) (v:=v) (x:=l) (y:=r)
      (fun i => (upper i l hl).trans_eq al) (fun i => (upper i r hr).trans_eq ar) t0 t1 b
    rwa [e,←eb] at z
  exact ⟨a,(lt_or_gt_of_ne ne).elim (fun h => join hy hq h ay aq)
    (fun h => join hq hy h aq ay),aq⟩

theorem retained_cover {B : Type} (F : ℝ → ℝ) (u v : A → ℝ) (U V : B → ℝ)
    (cf : Continuous F)
    (upper : ∀ a, ∀ x ∈ Icc (0:ℝ) 1, line (u a) (v a) x ≤ F x)
    (att : ∀ x ∈ Icc (0:ℝ) 1, ∃ a, F x=line (u a) (v a) x)
    (keep : ∀ a, LongPiece F (u a) (v a) → ∃ b, U b=u a ∧ V b=v a)
    (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    ∃ b, line (U b) (V b) q=F q := by
  obtain ⟨a,h,e⟩ := long_pieces_cover F u v cf upper att q hq
  obtain ⟨b,l,r⟩ := keep a h
  exact ⟨b,by rw [l,r,e]⟩
end InfoAudit
