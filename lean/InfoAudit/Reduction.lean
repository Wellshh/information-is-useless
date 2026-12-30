import InfoAudit.Channels

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

variable {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq A]
def mass (P : Law ι) (f : ι → A) (a : A) (i : ι) := if f i=a then P.w i else 0
def total (P : Law ι) (f : ι → A) (a : A) := ∑ i, mass P f a i
def post (P : Law ι) (f : ι → A) (a : A) := avg (mass P f a) P.q / total P f a

theorem disintegrate (P : Law ι) (f : ι → A) (g : A → ι → ℝ) :
    ∑ a, avg (mass P f a) (g a) = avg P.w (fun i => g (f i) i) := by
  unfold avg
  rw [sum_comm]
  simp [mass,ite_mul]

omit [Fintype A] in
theorem mass_nn (P : Law ι) (f : ι → A) (a : A) (i : ι) : 0 ≤ mass P f a i := by
  unfold mass
  split
  · exact P.nn i
  · exact le_rfl

omit [Fintype A] in
theorem total_nn (P : Law ι) (f : ι → A) (a : A) : 0 ≤ total P f a :=
  Finset.sum_nonneg fun i _ => mass_nn P f a i

omit [Fintype A] in
theorem zero_mass (P : Law ι) (f : ι → A) (a : A) (h : total P f a=0)
    (g : ι → ℝ) : avg (mass P f a) g=0 := by
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mass_nn P f a i)).mp h
  exact Finset.sum_eq_zero fun i hi => by rw [z i hi,zero_mul]

omit [Fintype A] in
theorem conservation (P : Law ι) (f : ι → A) (a : A) :
    total P f a*post P f a = avg (mass P f a) P.q := by
  by_cases h : total P f a=0
  · rw [h,zero_mul,zero_mass P f a h]
  exact mul_div_cancel₀ _ h

def decode (P : Law ι) (f : ι → A) : Law A where
  w := total P f
  q := post P f
  nn := total_nn P f
  unit := by
    have h := disintegrate P f (fun _ _ => 1)
    simpa [avg,total,P.unit] using h
  valid := by
    intro a
    have lo : 0 ≤ avg (mass P f a) P.q :=
      sum_nonneg fun i _ => mul_nonneg (mass_nn P f a i) (P.valid i).1
    have hi : avg (mass P f a) P.q ≤ total P f a :=
      sum_le_sum fun i _ => mul_le_of_le_one_right (mass_nn P f a i) (P.valid i).2
    refine ⟨div_nonneg lo (total_nn P f a),?_⟩
    rcases (total_nn P f a).eq_or_lt with h|h
    · simp [post,←h]
    exact (div_le_iff₀ h).2 (by linarith)
  mean := by
    change ∑ a, total P f a*post P f a = _
    simp_rw [conservation]
    exact (disintegrate P f (fun _ => P.q)).trans P.mean

omit [Fintype A] in
theorem fiber_jensen (P : Law ι) (f : ι → A) (a : A) :
    avg (mass P f a) (fun i => bits (P.q i)) ≤ total P f a * bits (post P f a) := by
  rcases (total_nn P f a).eq_or_lt with h|h
  · rw [zero_mass P f a h.symm,←h,zero_mul]
  let w := fun i => mass P f a i / total P f a
  have w1 : ∑ i, w i = 1 := by unfold w; rw [←sum_div]; exact div_self h.ne'
  have t := Real.strictConcave_binEntropy.concaveOn.le_map_sum
    (fun i _ => div_nonneg (mass_nn P f a i) h.le) w1 (fun i _ => P.valid i)
  simp only [smul_eq_mul,div_mul_eq_mul_div,←sum_div] at t
  change (∑ i, mass P f a i * Real.binEntropy (P.q i)) / total P f a ≤
    Real.binEntropy (post P f a) at t
  unfold avg bits
  simp_rw [←mul_div_assoc]
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  rw [mul_comm]
  exact (div_le_iff₀ h).mp t

theorem decoder_dpi (P : Law ι) (f : ι → A) : info (decode P f) ≤ info P := by
  have h := sum_le_sum (s:=univ) fun a _ => fiber_jensen P f a
  rw [disintegrate P f (fun _ i => bits (P.q i))] at h
  exact sub_le_sub_left h _

theorem decoder_reward (P : Law ι) (f : ι → A) (u v : A → ℝ) :
    avg (decode P f).w (fun a => line (u a) (v a) ((decode P f).q a)) =
      avg P.w (fun i => line (u (f i)) (v (f i)) (P.q i)) := by
  rw [←disintegrate P f (fun a i => line (u a) (v a) (P.q i))]
  apply sum_congr rfl
  intro a _
  change total P f a * line _ _ (post P f a) = _
  unfold avg line
  have e : ∀ i, mass P f a i * (P.q i*u a+(1-P.q i)*v a) =
      mass P f a i*P.q i*(u a-v a)+mass P f a i*v a := by intro i;ring
  simp_rw [e]
  rw [sum_add_distrib,←sum_mul,←sum_mul]
  change _ = avg (mass P f a) P.q*(u a-v a)+total P f a*v a
  rw [←conservation]
  ring

/-- Exact equivalence of achievable reward lower bounds. The retained alphabet
    need only cover the envelope, including breakpoints. -/
theorem rate_distortion (F : ℝ → ℝ) (u v : A → ℝ) (R V : ℝ)
    (upper : ∀ a, ∀ q ∈ Icc (0:ℝ) 1, line (u a) (v a) q ≤ F q)
    (attain : ∀ q ∈ Icc (0:ℝ) 1, ∃ a, line (u a) (v a) q = F q) :
    (∃ (T : Type) (_ : Fintype T) (P : Law T), info P ≤ R ∧
      V ≤ avg P.w (fun i => F (P.q i))) ↔
    (∃ Q : Law A, info Q ≤ R ∧
      V ≤ avg Q.w (fun a => line (u a) (v a) (Q.q a))) := by
  constructor
  · rintro ⟨T,inst,P,hR,hV⟩
    choose f hf using fun i => attain _ (P.valid i)
    refine ⟨decode P f,(decoder_dpi P f).trans hR,?_⟩
    rw [decoder_reward]
    simp_rw [hf]
    exact hV
  · rintro ⟨Q,hR,hV⟩
    exact ⟨A,inferInstance,Q,hR,hV.trans (avg_mono Q.nn (fun a _ => upper a _ (Q.valid a)))⟩

def reflect (P : Law ι) : Law (Bool × ι) where
  w := fun a => P.w a.2/2
  q := fun a => if a.1 then P.q a.2 else 1-P.q a.2
  nn := fun a => div_nonneg (P.nn _) (by norm_num)
  unit := by simp [Fintype.sum_prod_type,← sum_div,P.unit]
  valid := by
    intro a
    have h := P.valid a.2
    split
    · exact h
    · constructor <;> linarith [h.1,h.2]
  mean := by
    simp only [avg,Fintype.sum_prod_type,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
    rw [←sum_add_distrib]
    have e : ∀ i, P.w i/2*P.q i+P.w i/2*(1-P.q i)=P.w i/2 := by intro i;ring
    simp_rw [e]
    rw [←sum_div,P.unit]

theorem symmetrize (P : Law ι) (F : ℝ → ℝ) :
    avg (reflect P).w (fun a => F ((reflect P).q a)) = avg P.w (fun i => sym F (P.q i)) := by
  simp only [reflect,avg,Fintype.sum_prod_type,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold sym
  ring

theorem symmetric_rate (P : Law ι) : info (reflect P) = info P := by
  unfold info
  rw [symmetrize P bits]
  simp [sym,bits_symm]

end InfoAudit
