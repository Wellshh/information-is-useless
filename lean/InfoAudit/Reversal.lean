import InfoAudit.Portfolios

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

/-- Positive factor identity converts integer comparisons to entropy signs. -/
theorem integer_bridge (k j n a : ℕ) (k0 : 0 < k) (j0 : 0 < j) (e : n=k+j) :
    log ((n^n : ℕ) : ℝ) - log ((k^k*j^j*2^a : ℕ) : ℝ) =
      (n*bits (k/n) - a)*log 2 := by
  have kp : (0:ℝ) < k := by exact_mod_cast k0
  have jp : (0:ℝ) < j := by exact_mod_cast j0
  have en : (n:ℝ) = k+j := by exact_mod_cast e
  have np : (0:ℝ) < n := by linarith
  have h : 1-(k:ℝ)/n=j/n := by field_simp;linarith
  have l2 : 0 < log 2 := Real.log_pos (by norm_num)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,bits,Real.binEntropy,h,Real.log_inv]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,Real.log_div kp.ne' np.ne',
    Real.log_div jp.ne' np.ne']
  field_simp
  rw [en]
  ring

theorem integer_pos (k j n a : ℕ) (k0 : 0 < k) (j0 : 0 < j) (e : n=k+j)
    (lt : k^k*j^j*2^a < n^n) : (a:ℝ) < n*bits (k/n) := by
  have h := Real.log_lt_log (show (0:ℝ) < ↑(k^k*j^j*2^a : ℕ) by positivity)
    (show ((k^k*j^j*2^a : ℕ) : ℝ) < ↑(n^n : ℕ) by exact_mod_cast lt)
  have v := sub_pos.mpr h
  rw [integer_bridge k j n a k0 j0 e] at v
  exact sub_pos.mp (pos_of_mul_pos_left v (Real.log_pos (by norm_num)).le)

theorem integer_neg (k j n a : ℕ) (k0 : 0 < k) (j0 : 0 < j) (e : n=k+j)
    (lt : n^n < k^k*j^j*2^a) : (n:ℝ)*bits (k/n) < a := by
  have np : 0 < n := by omega
  have h := Real.log_lt_log (show (0:ℝ) < ↑(n^n : ℕ) by positivity)
    (show ((n^n : ℕ) : ℝ) < ↑(k^k*j^j*2^a : ℕ) by exact_mod_cast lt)
  have v := sub_neg.mpr h
  rw [integer_bridge k j n a k0 j0 e] at v
  exact sub_neg.mp (neg_of_mul_neg_left v (Real.log_pos (by norm_num)).le)

def revGap (p : ℝ) := 5*bits p-lowRisk p

theorem alternating :
    0 < revGap (1/2048) ∧ revGap (2/43) < 0 ∧
    0 < revGap (1/4) ∧ revGap (3/7) < 0 := by
  obtain ⟨a,b,c,d⟩ := entropy_signs
  have A := integer_pos 1 2047 2048 10 (by decide) (by decide) rfl a
  have B := integer_neg 2 41 43 20 (by decide) (by decide) rfl b
  have C := integer_pos 1 3 4 3 (by decide) (by decide) rfl (by rw [one_pow,one_mul];exact c)
  have D := integer_neg 3 4 7 7 (by decide) (by decide) rfl d
  norm_num [revGap,lowRisk,min_def] at A B C D ⊢
  all_goals repeat' constructor
  all_goals linarith

theorem three_changes :
    ∃ x y z : ℝ, x ∈ Ioo (1/2048:ℝ) (2/43) ∧ y ∈ Ioo (2/43:ℝ) (1/4) ∧
      z ∈ Ioo (1/4:ℝ) (3/7) ∧ revGap x = 0 ∧ revGap y = 0 ∧ revGap z = 0 := by
  obtain ⟨a,b,c,d⟩ := alternating
  have h : Continuous revGap := by unfold revGap bits lowRisk; fun_prop
  obtain ⟨x,hx,ex⟩ := interior_root (by norm_num) h.continuousOn a b
  obtain ⟨y,hy,ey⟩ := interior_root (g:=fun p => -revGap p)
    (x:=2/43) (y:=1/4) (by norm_num) h.neg.continuousOn (neg_pos.mpr b) (neg_neg_of_pos c)
  obtain ⟨z,hz,ez⟩ := interior_root (by norm_num) h.continuousOn c d
  exact ⟨x,y,z,hx,hy,hz,ex,neg_eq_zero.mp ey,ez⟩

theorem first_piece {p : ℝ} (h : p ≤ 2/43) :
    revGap p = diff 5 1 50 p := by
  unfold revGap lowRisk diff
  rw [min_eq_left (le_min (by linarith : 50*p ≤ 2+7*p) (by linarith : 50*p ≤ 5))]
  ring

theorem middle_piece {p : ℝ} (h : 2/43 ≤ p) (k : p ≤ 3/7) :
    revGap p = diff 5 (-1) 7 p := by
  unfold revGap lowRisk diff
  rw [min_eq_left (by linarith : 2+7*p ≤ 5),min_eq_right (by linarith : 2+7*p ≤ 50*p)]
  ring

theorem no_tail {p : ℝ} (h : 3/7 ≤ p) (k : p < 1/2) : revGap p < 0 := by
  have e := bits_mono (by linarith : 0 ≤ p) k le_rfl
  rw [bits_half] at e
  unfold revGap lowRisk
  rw [min_eq_right (by linarith : 5 ≤ 2+7*p),min_eq_right (by linarith : 5 ≤ 50*p)]
  linarith

theorem exactly_three :
    ∃ x y z : ℝ, 0 < x ∧ x < y ∧ y < z ∧ z < 1/2 ∧
      ∀ p ∈ Ioo (0:ℝ) (1/2), revGap p = 0 ↔ p=x ∨ p=y ∨ p=z := by
  obtain ⟨x,y,z,⟨x0,x1⟩,⟨y0,y1⟩,⟨z0,z1⟩,ex,ey,ez⟩ := three_changes
  refine ⟨x,y,z,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro p hp
  obtain ⟨p0,p1⟩ := hp
  constructor
  · intro ep
    by_cases a : p ≤ 2/43
    · left
      rw [first_piece a] at ep
      rw [first_piece x1.le] at ex
      have e0 : diff 5 1 50 0 = 0 := by norm_num [diff,bits_zero]
      rcases lt_trichotomy p x with t|t|t
      · linarith [three_zeros_impossible (by norm_num) le_rfl p0 t (by linarith) e0 ex]
      · exact t
      · linarith [three_zeros_impossible (by norm_num) le_rfl (by linarith : 0 < x) t (by linarith) e0 ep]
    right
    have b : p < 3/7 := by by_contra! v;linarith [no_tail v p1]
    rw [middle_piece (by linarith) b.le] at ep
    rw [middle_piece y0.le (by linarith)] at ey
    rw [middle_piece (by linarith) z1.le] at ez
    have yz : y < z := by linarith
    rcases lt_trichotomy p y with t|t|t
    · linarith [three_zeros_impossible (by norm_num) p0.le t yz (by linarith) ep ez]
    · exact Or.inl t
    rcases lt_trichotomy p z with u|u|u
    · linarith [three_zeros_impossible (by norm_num) (by linarith) t u (by linarith) ey ez]
    · exact Or.inr u
    · linarith [three_zeros_impossible (by norm_num) (by linarith) yz u (by linarith) ey ep]
  · rintro (rfl|rfl|rfl) <;> assumption

end InfoAudit
