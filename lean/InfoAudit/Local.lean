import InfoAudit.Channels

import InfoAudit.Concrete
noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

open Filter Topology
variable {A : Type} [Finite A]

/-- Equal prior slopes imply the same action stays optimal on an open interval. -/
theorem local_affine (u v : A → ℝ) (a : A)
    (top : ∀ b, line (u b) (v b) (1/2) ≤ line (u a) (v a) (1/2))
    (same : ∀ b, line (u b) (v b) (1/2) = line (u a) (v a) (1/2) →
      u b-v b=u a-v a) :
    ∀ᶠ q in 𝓝 (1/2:ℝ), ∀ b, line (u b) (v b) q ≤ line (u a) (v a) q := by
  rw [Filter.eventually_all]
  intro b
  rcases (top b).eq_or_lt with e|h
  · have s := same b e
    apply Eventually.of_forall
    intro q
    unfold line at *
    linarith [congrArg (fun x : ℝ => q*x) s]
  · have f : Continuous (line (u a) (v a)) := by unfold line;fun_prop
    have g : Continuous (line (u b) (v b)) := by unfold line;fun_prop
    exact (g.continuousAt.eventually_lt f.continuousAt h).mono fun _ ht => ht.le

theorem high_information (F : ℝ → ℝ) (a b : ℝ) (ha : F 1=1) (hb : F 0=1)
    (h0 : F (1/2)<1) (left : ∀ p ∈ Icc (0:ℝ) 1, line a 1 p ≤ F p)
    (right : ∀ p ∈ Icc (0:ℝ) 1, line 1 b p ≤ F p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Ioo (0:ℝ) δ, 0 < gap F p := by
  let m := (2-a-b)/2
  let C := 1-F (1/2)
  have cp : 0 < C := sub_pos.mpr h0
  refine ⟨min (1/2) (exp (-(m*log 2)/C)),lt_min (by norm_num) (exp_pos _),?_⟩
  rintro p ⟨hp,ht⟩
  obtain ⟨ph,pe⟩ := lt_min_iff.mp ht
  have d := high_edge hp (by linarith) cp (small_enough hp cp pe)
  have l := left p ⟨hp.le,by linarith⟩
  have r := right (1-p) ⟨by linarith,by linarith⟩
  unfold gap sym erase
  rw [hb,ha]
  unfold diff m C at d
  unfold line at l r
  linarith

theorem kink_ranking (F : ℝ → ℝ) {a b c d : ℝ}
    (ha : F 1=1) (hb : F 0=1) (h0 : F (1/2)<1)
    (l0 : line a b (1/2)=F (1/2)) (r0 : line c d (1/2)=F (1/2))
    (l : ∀ q ∈ Icc (0:ℝ) 1, line a b q ≤ F q)
    (r : ∀ q ∈ Icc (0:ℝ) 1, line c d q ≤ F q) (sl : a-b<c-d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Ioo (1/2-δ) (1/2:ℝ), 0 < gap F p := by
  let C := 1-F (1/2)
  let k := (c-d-(a-b))/2
  have cp : 0 < C := sub_pos.mpr h0
  have kp : 0 < k := by unfold k;linarith
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨min (1/2) (k*log 2/(4*C)),lt_min (by norm_num) (by positivity),?_⟩
  rintro p ⟨lo,hi⟩
  have h := lt_min_iff.mp (show 1/2-p < min (1/2) (k*log 2/(4*C)) by linarith)
  have pp : 0 < p := by linarith [h.1]
  have small := (lt_div_iff₀ (by positivity : 0 < 4*C)).mp h.2
  have z := Ordered.kink_wins realLog C k p (1/2-p) cp pp (by ring) (by linarith)
    (by change _ < k*log 2;linarith)
  rw [bits_real] at z
  have ll := l p ⟨pp.le,by linarith⟩
  have rr := r (1-p) ⟨by linarith,by linarith⟩
  unfold gap sym erase
  rw [hb,ha]
  unfold C k at z
  unfold line at ll rr l0 r0
  linarith

theorem gap_iff {l u : ℝ} (l0 : 0 ≤ l) (lh : l ≤ 1/2) (hu : 1/2 ≤ u)
    (u1 : u ≤ 1) (lu : l < u) :
    1-bits (max l (1-u)) < cap l u ↔ l<1/2 ∧ 1/2<u ∧ l+u≠1 := by
  refine ⟨fun h => ?_,fun h => strict_gap l0 h.1 h.2.1 u1 h.2.2⟩
  have a : l < 1/2 := by
    by_contra! no
    have e : l=1/2 := by linarith
    unfold cap line weight at h
    rw [max_eq_left (by linarith : 1-u ≤ l),e,div_self (by linarith : u-1/2≠0)] at h
    linarith
  have b : 1/2 < u := by
    by_contra! no
    have e : u=1/2 := by linarith
    unfold cap line weight at h
    rw [max_eq_right (by linarith : l ≤ 1-u),bits_symm,e,sub_self,zero_div] at h
    linarith
  refine ⟨a,b,?_⟩
  intro eq
  have z : bits l=bits u := by rw [show l=1-u by linarith,bits_symm]
  unfold cap line at h
  rw [max_eq_left (by linarith : 1-u ≤ l),z] at h
  linarith

theorem peak_identity {p C b m : ℝ} (pp : 0 < p) (ph : p < 1)
    (cp : 0 < C) (stat : C*((log (1-p)-log p)/log 2)=m) :
    diff C b m p = b-1+C*(log (1+exp (-(m/C)*log 2))/log 2) := by
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have u := sub_pos.mpr ph
  have e : -(m/C)*log 2 = log p - log (1-p) := by rw [←stat];field_simp;ring
  rw [e,Real.exp_sub,Real.exp_log pp,Real.exp_log u,
    show 1+p/(1-p)=(1-p)⁻¹ by field_simp;ring,Real.log_inv,←stat]
  unfold diff bits Real.binEntropy
  simp only [Real.log_inv]
  ring

end InfoAudit
