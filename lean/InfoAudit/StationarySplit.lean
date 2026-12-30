import InfoAudit.Channels
noncomputable section
namespace InfoAudit.Search
open Finset
set_option maxHeartbeats 1800000

open Set Real
def peak (C m : ℝ) := 1/(1+exp (m*log 2/C))
def cut (C m a b : ℝ) := max a (min b (peak C m))

theorem peak_range (C m : ℝ) : peak C m ∈ Ioo (0:ℝ) 1 := by
  unfold peak
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [exp_pos (m*log 2/C)])⟩

theorem slope_drop {u v C m b : ℝ} (hc : 0 < C) (hu : 0 < u) (uv : u < v) (hv : v < 1) :
    deriv (diff C b m) v < deriv (diff C b m) u := by
  rw [(diff_derivative C b m (hu.trans uv).ne' hv.ne).deriv,
    (diff_derivative C b m hu.ne' (uv.trans hv).ne).deriv]
  have h := sub_lt_sub (Real.log_lt_log (show 0 < 1-v by linarith)
    (show 1-v<1-u by linarith)) (Real.log_lt_log hu uv)
  linarith [mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right h (Real.log_pos (by norm_num : (1:ℝ)<2))) hc]

theorem peak_deriv (C m b : ℝ) (cp : 0 < C) : deriv (diff C b m) (peak C m)=0 := by
  obtain ⟨p,q⟩ := peak_range C m
  rw [(diff_derivative C b m p.ne' q.ne).deriv,(stationary p q cp).mpr rfl]
  ring

theorem split (C m b a z : ℝ) (cp : 0 < C) (a0 : 0 ≤ a) (az : a ≤ z) (z1 : z ≤ 1/2) :
    cut C m a z ∈ Icc a z ∧
    StrictMonoOn (diff C b m) (Icc a (cut C m a z)) ∧
    StrictAntiOn (diff C b m) (Icc (cut C m a z) z) := by
  have cc : Continuous (diff C b m) := by unfold diff bits;fun_prop
  obtain ⟨hp,hq⟩ := peak_range C m
  refine ⟨⟨le_max_left _ _,max_le az (min_le_left _ _)⟩,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cc.continuousOn
    intro p h
    rw [interior_Icc] at h
    have u : p<peak C m :=
      (lt_min_iff.mp ((lt_max_iff.mp h.2).resolve_left (not_lt.mpr h.1.le))).2
    exact (peak_deriv C m b cp).symm.trans_lt (slope_drop cp (a0.trans_lt h.1) u hq)
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cc.continuousOn
    intro p h
    rw [interior_Icc] at h
    have u : peak C m<p :=
      (min_lt_iff.mp (max_lt_iff.mp h.1).2).resolve_left (not_lt.mpr h.2.le)
    exact (slope_drop cp hp u (by linarith [h.2])).trans_eq (peak_deriv C m b cp)

theorem clipped_max (C m b a z : ℝ) (cp : 0 < C) (a0 : 0 ≤ a) (az : a ≤ z) (z1 : z ≤ 1/2) :
    IsGreatest ((diff C b m) '' Icc a z) (diff C b m (cut C m a z)) := by
  obtain ⟨h,L,H⟩ := split C m b a z cp a0 az z1
  refine ⟨⟨_,h,rfl⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  rcases le_total p (cut C m a z) with e|e
  · exact L.monotoneOn ⟨hp.1,e⟩ ⟨h.1,le_rfl⟩ e
  · exact H.antitoneOn ⟨le_rfl,h.2⟩ ⟨e,hp.2⟩ e
end InfoAudit.Search
