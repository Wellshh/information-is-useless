import InfoAudit.Extensions
import Mathlib.Analysis.Convex.Slope
noncomputable section
namespace InfoAudit
open Finset
set_option maxHeartbeats 1800000

open Set
theorem interior_price {B : ℝ → ℝ} (hc : ConcaveOn ℝ (Icc (0:ℝ) 1) B)
    (hm : MonotoneOn B (Icc (0:ℝ) 1)) {R : ℝ} (h : R ∈ Ioo (0:ℝ) 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ r ∈ Icc (0:ℝ) 1, B r ≤ B R+ρ*(r-R) := by
  let D := (fun r => (B r-B R)/(r-R)) '' Ioc R 1
  have one : (1:ℝ) ∈ Ioc R 1 := ⟨h.2,le_rfl⟩
  have ne : D.Nonempty := ⟨_,1,one,rfl⟩
  have le (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (xr : x<R) :
      ∀ y ∈ D, y ≤ (B R-B x)/(R-x) := by
    rintro _ ⟨z,hz,rfl⟩
    exact hc.slope_anti_adjacent hx ⟨(h.1.trans hz.1).le,hz.2⟩ xr hz.1
  have bd : BddAbove D := ⟨_,le 0 (by norm_num) h.1⟩
  refine ⟨sSup D,?_,?_⟩
  · refine le_trans ?_ (le_csSup bd (show (B 1-B R)/(1-R) ∈ D from ⟨_,one,rfl⟩))
    exact div_nonneg (sub_nonneg.mpr (hm ⟨h.1.le,h.2.le⟩ (by norm_num) h.2.le))
      (sub_nonneg.mpr h.2.le)
  intro r hr
  rcases lt_trichotomy r R with a|a|a
  · have b := (le_div_iff₀ (sub_pos.mpr a)).mp (csSup_le ne (le _ hr a))
    linarith
  · rw [a];ring_nf;exact le_rfl
  · have b := (div_le_iff₀ (sub_pos.mpr a)).mp (le_csSup bd
      (show (B r-B R)/(r-R) ∈ D from ⟨r,⟨a,hr.2⟩,rfl⟩))
    linarith

def prices (F : ℝ → ℝ) (R : ℝ) := {v | ∃ ρ U : ℝ, 0 ≤ ρ ∧
  (∀ p ∈ Icc (0:ℝ) 1, sym F p-ρ*(1-bits p) ≤ U) ∧ v=U+ρ*R}

theorem dual_equality (F : ℝ → ℝ) (hf : Continuous F)
    (top : ∀ p ∈ Icc (0:ℝ) 1, sym F p ≤ sym F 0)
    {R : ℝ} (hR : R ∈ Ioo (0:ℝ) 1) :
    ∃ v, IsGreatest {y | mixes F R y} v ∧ IsLeast (prices F R) v ∧
      sInf (prices F R)=v := by
  obtain ⟨B,att,ub,hc,maj,_⟩ := symmetric_opt F hf
  have hm : MonotoneOn B (Icc (0:ℝ) 1) := by
    intro r hr R' hR' e
    obtain ⟨y,hy,le⟩ := budget_fill F top e hR'.2 (att r hr)
    exact le.trans (ub _ _ hy)
  have x := att R ⟨hR.1.le,hR.2.le⟩
  obtain ⟨ρ,hρ,d⟩ := interior_price hc hm hR
  have lo : IsLeast (prices F R) (B R) := by
    constructor
    · refine ⟨ρ,B R-ρ*R,hρ,?_,by ring⟩
      intro p hp
      linarith [maj p hp,d _ (rate_unit hp)]
    · rintro _ ⟨a,b,ha,hb,rfl⟩
      exact price_bound x ha le_rfl hb
  exact ⟨B R,⟨x,fun _ e => ub _ _ e⟩,lo,lo.csInf_eq⟩
end InfoAudit
