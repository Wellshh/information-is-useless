import InfoAudit.Mixtures

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

/- Support = arbitrary crossover parameters, including complements. -/
variable {ι : Type} [Fintype ι]
def pairLaw (w p : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i=1)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) : Law (Bool × ι) where
  w := fun a => w a.2/2
  q := fun a => if a.1 then p a.2 else 1-p a.2
  nn := fun a => div_nonneg (hw _) (by norm_num)
  unit := by simp [Fintype.sum_prod_type,← sum_div,h1]
  valid := by
    intro a
    have h := hp a.2
    split
    · exact h
    · constructor <;> linarith [h.1,h.2]
  mean := by
    simp only [avg,Fintype.sum_prod_type,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
    rw [←sum_add_distrib]
    have e : ∀ i, w i/2*p i+w i/2*(1-p i)=w i/2 := by intro i;ring
    simp_rw [e]
    rw [←sum_div,h1]

theorem pair_expectation (w p : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i=1)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (F : ℝ → ℝ) :
    let P := pairLaw w p hw h1 hp
    avg P.w (fun a => F (P.q a)) = avg w (fun i => sym F (p i)) := by
  simp only [pairLaw,avg,Fintype.sum_prod_type,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold sym
  ring

theorem pair_rate (w p : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i=1)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    info (pairLaw w p hw h1 hp)=avg w (fun i => 1-bits (p i)) := by
  unfold info
  rw [pair_expectation w p hw h1 hp bits]
  simp [sym,bits_symm,avg,mul_sub,sum_sub_distrib,h1]

theorem rate_unit {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    1-bits p ∈ Icc (0:ℝ) 1 := by
  have l2 : 0 < log 2 := Real.log_pos (by norm_num)
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ l2).2 (by simpa using (Real.binEntropy_le_log_two (p:=p)))),
    sub_le_self _ (div_nonneg (Real.binEntropy_nonneg hp.1 hp.2) l2.le)⟩

theorem majorant (F G : ℝ → ℝ) (hc : ConcaveOn ℝ (Icc (0:ℝ) 1) G)
    (h : ∀ p ∈ Icc (0:ℝ) 1, sym F p ≤ G (1-bits p))
    (w p : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i=1)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    avg w (fun i => sym F (p i)) ≤ G (avg w (fun i => 1-bits (p i))) := by
  have he := hc.le_map_sum (fun i _ => hw i) h1 (fun i _ => rate_unit (hp i))
  simp only [smul_eq_mul] at he
  exact (avg_mono hw fun i _ => h _ (hp i)).trans he

def mixes (F : ℝ → ℝ) (R V : ℝ) :=
    ∃ (I : Type) (_ : Fintype I) (w p : I → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i)=1 ∧
      (∀ i, p i ∈ Icc (0:ℝ) 1) ∧ avg w (fun i => 1-bits (p i))=R ∧
      avg w (fun i => sym F (p i))=V

theorem one_mix (F : ℝ → ℝ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    mixes F (1-bits p) (sym F p) := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => p,fun _ => zero_le_one,by simp,
    fun _ => hp,?_,?_⟩ <;> simp [avg]

theorem join_mix {F : ℝ → ℝ} {r s u v a b : ℝ}
    (x : mixes F r u) (y : mixes F s v) (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=1) :
    mixes F (a*r+b*s) (a*u+b*v) := by
  obtain ⟨I,instI,w,p,hw,w1,hp,rfl,rfl⟩ := x
  obtain ⟨J,instJ,z,q,hz,z1,hq,rfl,rfl⟩ := y
  refine ⟨I ⊕ J,inferInstance,Sum.elim (fun i => a*w i) (fun j => b*z j),
    Sum.elim p q,?_,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact mul_nonneg ha (hw i)
    · exact mul_nonneg hb (hz j)
  · simp [Fintype.sum_sum_type,←mul_sum,w1,z1,ab]
  · rintro (i|j)
    · exact hp i
    · exact hq j
  · simp [Fintype.sum_sum_type,avg,mul_assoc,←mul_sum]
  · simp [Fintype.sum_sum_type,avg,mul_assoc,←mul_sum]

/-- The upper boundary of the attainable region is the least concave majorant.
    The certificate B is any pointwise attained upper boundary. -/
theorem least_concave (F B : ℝ → ℝ)
    (att : ∀ r ∈ Icc (0:ℝ) 1, mixes F r (B r))
    (ub : ∀ r v, mixes F r v → v ≤ B r) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) B ∧
    (∀ p ∈ Icc (0:ℝ) 1, sym F p ≤ B (1-bits p)) ∧
    (∀ G : ℝ → ℝ, ConcaveOn ℝ (Icc (0:ℝ) 1) G →
      (∀ p ∈ Icc (0:ℝ) 1, sym F p ≤ G (1-bits p)) →
      ∀ r ∈ Icc (0:ℝ) 1, B r ≤ G r) := by
  refine ⟨⟨convex_Icc _ _,?_⟩,fun _ hp => ub _ _ (one_mix F hp),?_⟩
  · intro x hx y hy a b ha hb ab
    exact ub _ _ (join_mix (att x hx) (att y hy) ha hb ab)
  · intro G hc hg r hr
    obtain ⟨I,inst,w,p,hw,h1,hp,he,hv⟩ := att r hr
    have h := majorant F G hc hg w p hw h1 hp
    rwa [he,hv] at h
end InfoAudit
