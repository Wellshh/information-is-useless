import InfoAudit.Posterior

/- T3. Scalar channel identities and segment geometry. -/
noncomputable section
open Set
namespace InfoAudit

def sym (F : ℝ → ℝ) (p : ℝ) := (F p + F (1-p))/2
def erase (F : ℝ → ℝ) (e : ℝ) := e*F (1/2)+(1-e)*((F 0+F 1)/2)
def gap (F : ℝ → ℝ) (p : ℝ) := sym F p - erase F (bits p)
def diff (C b m p : ℝ) := b-m*p-1+C*bits p

theorem bsc_posterior (p : ℝ) :
    (1/2*p)/(1/2*p+1/2*(1-p)) = p ∧
    (1/2*(1-p))/(1/2*p+1/2*(1-p)) = 1-p := by
  rw [show (1:ℝ)/2*p+1/2*(1-p) = 1/2 by ring]
  constructor <;> ring

theorem matched_info (p : ℝ) :
    1-(bits p+bits (1-p))/2 =
    1-(bits p*bits (1/2)+(1-bits p)*(bits 0+bits 1)/2) := by
  have h1 : bits 1 = 0 := by simpa [bits_zero] using bits_symm 0
  rw [bits_symm, bits_half, bits_zero, h1]; ring

theorem bec_gain (F : ℝ → ℝ) (e : ℝ) :
    erase F e-F (1/2) = (1-e)*((F 0+F 1)/2-F (1/2)) := by
  unfold erase; ring

theorem sym_segment (F : ℝ → ℝ) {b m p : ℝ} (seg : sym F p = b-m*p)
    (ha : F 1 = 1) (hb : F 0 = 1) :
    gap F p = diff (1-F (1/2)) b m p := by
  unfold gap erase diff; rw [seg,ha,hb]; ring

theorem low_flat (F : ℝ → ℝ) {p : ℝ} (hp : 0 ≤ p) (ph : p < 1/2)
    (flat : sym F p = F (1/2)) (c : F (1/2) < (F 0+F 1)/2) : gap F p < 0 := by
  have h := bits_mono hp ph le_rfl
  rw [bits_half] at h
  unfold gap; rw [flat]
  linarith [bec_gain F (bits p),mul_pos (sub_pos.mpr h) (sub_pos.mpr c)]

theorem high_edge {p C m : ℝ} (hp : 0 < p) (p1 : p < 1) (hc : 0 < C)
    (tiny : m*Real.log 2 < -C*Real.log p) :
    0 < diff C 1 m p := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : Real.log (1-p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hnon := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1-p) hn
  have he : m*p < C*bits p := by
    unfold bits
    rw [← mul_div_assoc,lt_div_iff₀ hl]
    unfold Real.binEntropy; simp only [Real.log_inv]
    linarith [mul_lt_mul_of_pos_right tiny hp,mul_nonpos_of_nonneg_of_nonpos hc.le hnon]
  unfold diff; linarith

theorem small_enough {p C m : ℝ} (hp : 0 < p) (hc : 0 < C)
    (h : p < Real.exp (-(m*Real.log 2)/C)) :
    m*Real.log 2 < -C*Real.log p := by
  have hlog := (Real.log_lt_iff_lt_exp hp).mpr h
  linarith [(lt_div_iff₀ hc).mp hlog]

theorem bits_strict {x y t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≠ y) (ht : 0 < t) (ht' : t < 1) :
    t*bits x+(1-t)*bits y < bits (t*x+(1-t)*y) := by
  have h := Real.strictConcave_binEntropy.2 hx hy hxy ht (sub_pos.mpr ht')
    (by ring : t + (1-t) = 1)
  simp only [smul_eq_mul] at h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold bits
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_lt_div_of_pos_right h h2

theorem bsc_guess_advantage {p : ℝ} (hp : 0 < p) (ph : p < 1/2) :
    p < bits p / 2 := by
  have h := bits_strict (x:=1/2) (y:=0) (t:=2*p)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by norm_num) (by linarith) (by linarith)
  rw [bits_half,bits_zero,show 2*p*(1/2)+(1-2*p)*0=p by ring] at h
  linarith

theorem garbled_posterior {p t : ℝ} (ph : p ≤ 1/2) (ht : t ∈ Icc (0:ℝ) 1) :
    line p (1-p) t ∈ Icc p (1-p) := by
  unfold line
  constructor <;> nlinarith [ht.1,ht.2]

theorem three_zeros_impossible {x y z C b m : ℝ}
    (hc : 0 < C) (x0 : 0 ≤ x) (xy : x < y) (yz : y < z) (z1 : z ≤ 1)
    (hx : diff C b m x = 0) (hz : diff C b m z = 0) :
    0 < diff C b m y := by
  let t := (z-y)/(z-x)
  have d : 0 < z-x := by linarith
  have t0 : 0 < t := div_pos (by linarith) d
  have t1 : t < 1 := (div_lt_iff₀ d).2 (by linarith)
  have eq : t*x+(1-t)*z = y := by unfold t;field_simp;ring
  have h := bits_strict (x:=x) (y:=z) ⟨x0,by linarith⟩ ⟨by linarith,z1⟩
    (by linarith) t0 t1
  rw [eq] at h
  unfold diff at *
  linarith [mul_lt_mul_of_pos_left h hc,congrArg (fun v : ℝ => t*v) hx,
    congrArg (fun v : ℝ => (1-t)*v) hz,congrArg (fun v : ℝ => m*v) eq]

theorem stationary {p C m : ℝ} (hp : 0 < p) (p1 : p < 1) (hc : 0 < C) :
    (C*((Real.log (1-p)-Real.log p)/Real.log 2) = m) ↔
      p = 1/(1+Real.exp (m*Real.log 2/C)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have d : 0 < 1-p := by linarith
  have e : 0 < Real.exp (m*Real.log 2/C) := Real.exp_pos _
  rw [← Real.log_div d.ne' hp.ne',← mul_div_assoc,div_eq_iff h2.ne',
    mul_comm C,← eq_div_iff hc.ne',← Real.exp_injective.eq_iff,Real.exp_log (div_pos d hp),
    div_eq_iff hp.ne',eq_div_iff (show 1+Real.exp (m*Real.log 2/C) ≠ 0 by positivity)]
  constructor <;> intro hh <;> linarith

theorem diff_derivative {p : ℝ} (C b m : ℝ) (hp : p ≠ 0) (hp' : p ≠ 1) :
    HasDerivAt (diff C b m)
      (-m+C*((Real.log (1-p)-Real.log p)/Real.log 2)) p := by
  have a := (hasDerivAt_const p b).sub ((hasDerivAt_id' p).const_mul m)
  have e := ((Real.hasDerivAt_binEntropy hp hp').div_const (Real.log 2)).const_mul C
  simpa [diff,bits] using ((a.sub_const 1).add e)

theorem interior_root {g : ℝ → ℝ} {x y : ℝ} (xy : x ≤ y)
    (h : ContinuousOn g (Icc x y)) (hx : 0 < g x) (hy : g y < 0) :
    ∃ z ∈ Ioo x y, g z = 0 := by
  obtain ⟨z,hz,h0⟩ := intermediate_value_Icc' xy h (show (0:ℝ) ∈ Icc (g y) (g x) from ⟨hy.le,hx.le⟩)
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, h0⟩
  · intro e; subst z; linarith
  · intro e; subst z; linarith

/-- A strict kink gives an explicit sufficient inequality on a neighborhood. -/
theorem kink_side {k t C h : ℝ} (ht : 0 < t) (c : 0 < C)
    (small : (1-h)/t < k/C) : C*(1-h) < k*t := by
  linarith [(div_lt_div_iff₀ ht c).mp small]

theorem entropy_ratio {x y : ℝ} (x0 : 0 < x) (xy : x < y) (y1 : y ≤ 1) :
    bits y / y < bits x / x := by
  have y0 := x0.trans xy
  have h := bits_strict (x:=y) (y:=0) ⟨y0.le,y1⟩ ⟨le_rfl,by norm_num⟩ y0.ne'
    (div_pos x0 y0) ((div_lt_iff₀ y0).2 (by linarith))
  rw [bits_zero, mul_zero, add_zero, add_zero, div_mul_cancel₀ _ y0.ne'] at h
  rw [div_lt_div_iff₀ y0 x0]
  rw [div_mul_eq_mul_div] at h
  linarith [(div_lt_iff₀ y0).mp h]

end InfoAudit
