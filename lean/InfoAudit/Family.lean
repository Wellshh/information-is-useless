import InfoAudit.Optimal

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

/-- For the independent blocks, "a" and "b" are the posterior probabilities
    that the respective full triple uses even parity; partial projections are
    fair. Entries are the seven possible miss types before minimization. -/
def seven (g a b : ℝ) :=
  min (min (a/8) (a*g/4))
    (min (min (b/8) (b*g/4)) (min (1/16) (min (g/8) (g*g/4))))

theorem complete_reduction {g u v q : ℝ} (gp : 0 ≤ g) (gh : g ≤ 1/2)
    (up : 0 ≤ u) (vp : 0 ≤ v) (hq : q ∈ Icc (0:ℝ) 1) :
    seven g (u*q) (v*(1-q))=risk g u v q := by
  have ap := mul_nonneg up hq.1
  have bp := mul_nonneg vp (sub_nonneg.mpr hq.2)
  have c := compromise_dominates g gp gh
  unfold seven
  rw [min_eq_right (by linarith [mul_le_mul_of_nonneg_left gh ap] : u*q*g/4 ≤ u*q/8),
      min_eq_right (by linarith [mul_le_mul_of_nonneg_left gh bp] : v*(1-q)*g/4 ≤ v*(1-q)/8),
      min_eq_right c.2.1,min_eq_right c.2.2,best_risk g u v q gp]
  congr 1
  · ring
  · congr 1;ring

theorem parity_gap {p g : ℝ} (gp : 0 < g) (gh : g ≤ 1/2) (ph : p ≤ 1/2) :
    gap (PF g) p=g/4*(g*bits p-min p g) := by
  unfold gap
  rw [parity_bsc g ph,parity_bec gp.le gh]
  ring

theorem parity_unique {g : ℝ} (gp : 0 < g) (gh : g < 1/2) :
    ∃! p, p ∈ Ioo (0:ℝ) (1/2) ∧ gap (PF g) p=0 := by
  obtain ⟨p,⟨hp,eq⟩,uniq⟩ := parity_crossing gp gh
  refine ⟨p,⟨⟨hp.1,hp.2.trans gh⟩,?_⟩,?_⟩
  · rw [parity_gap gp gh.le (hp.2.trans gh).le,min_eq_left hp.2.le,eq,sub_self,mul_zero]
  · rintro y ⟨⟨yp,yh⟩,hy⟩
    rw [parity_gap gp gh.le yh.le] at hy
    have z := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (by positivity))
    rcases lt_or_ge y g with h|h
    · rw [min_eq_left h.le] at z
      exact uniq y ⟨⟨yp,h⟩,z⟩
    rw [min_eq_right h] at z
    have lt := bits_mono yp.le yh le_rfl
    rw [bits_half] at lt
    linarith [mul_lt_mul_of_pos_left lt gp]

theorem half_no_cross {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) : 0 < gap (PF (1/2)) p := by
  rw [parity_gap (by norm_num) le_rfl hp.2.le,min_eq_left hp.2.le]
  linarith [bsc_guess_advantage hp.1 hp.2]

/-- A fixed compromise action's cell cannot attain a zero endpoint when g>0.
    The edge construction uses a specialist instead. -/
theorem compromise_not_edge {g u v : ℝ} (gp : 0 < g) (vp : 0 ≤ v) :
    risk g u v 0 < g/4*g := by
  unfold risk
  rw [mul_zero,min_eq_left (le_min (mul_nonneg vp (by norm_num)) gp.le),mul_zero]
  positivity

end InfoAudit
