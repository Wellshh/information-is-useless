import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Choose

/- T1 and T2. Finite alphabets. The posterior is explicit, including possible zero masses. -/
noncomputable section
namespace InfoAudit
open Finset
variable {ι A : Type} [Fintype ι]

def avg (w x : ι → ℝ) := ∑ i, w i * x i

structure Law (ι : Type) [Fintype ι] where
  w : ι → ℝ
  q : ι → ℝ
  nn : ∀ i, 0 ≤ w i
  unit : ∑ i, w i = 1
  valid : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1
  mean : avg w q = 1/2

def line (a b q : ℝ) := q * a + (1-q) * b

theorem avg_line (w x : ι → ℝ) (hw : ∑ i, w i = 1) (a b : ℝ) :
    avg w (fun i => line a b (x i)) = line a b (avg w x) := by
  unfold line avg
  calc
    _ = ∑ i, ((w i * x i) * a + (w i - w i * x i) * b) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, hw]

theorem avg_const (w : ι → ℝ) (h : ∑ i, w i = 1) (c : ℝ) :
    avg w (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul, h, one_mul]

theorem avg_mono {w f g : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, 0 < w i → f i ≤ g i) : avg w f ≤ avg w g := by
  apply sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with he|hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h i hp) hp.le

theorem posterior_realization (P : Law ι) :
    ∃ a b : ι → ℝ, (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧
      (∑ i, a i) = 1 ∧ (∑ i, b i) = 1 ∧
      ∀ i, (a i+b i)/2 = P.w i ∧ (0 < P.w i → a i/(a i+b i) = P.q i) := by
  have hm := P.mean
  unfold avg at hm
  refine ⟨fun i => 2*(P.w i*P.q i), fun i => 2*(P.w i-P.w i*P.q i), ?_, ?_, ?_, ?_⟩
  · intro i
    have hw := P.nn i
    have hq := P.valid i
    constructor
    · exact mul_nonneg (by norm_num) (mul_nonneg hw hq.1)
    · nlinarith [mul_nonneg hw (sub_nonneg.mpr hq.2)]
  · rw [← mul_sum,hm]; norm_num
  · rw [← mul_sum,sum_sub_distrib,P.unit,hm]; norm_num
  · intro i
    dsimp
    constructor
    · ring
    · intro hw
      apply (div_eq_iff (by linarith : 2*(P.w i*P.q i)+2*(P.w i-P.w i*P.q i) ≠ 0)).2
      ring

theorem posterior_necessity (w q a : ι → ℝ) (ha : ∑ i, a i = 1)
    (h : ∀ i, w i * q i = a i / 2) : avg w q = 1/2 := by
  unfold avg
  simp_rw [h]
  rw [← sum_div, ha]

def Active (F : ℝ → ℝ) (a b q : ℝ) := F q = line a b q

theorem zero_gain (P : Law ι) (F : ℝ → ℝ) (a b : ℝ)
    (optimal : Active F a b (1/2))
    (upper : ∀ q ∈ Set.Icc (0 : ℝ) 1, line a b q ≤ F q) :
    avg P.w (fun i => F (P.q i)) = F (1/2) ↔
      ∀ i, 0 < P.w i → Active F a b (P.q i) := by
  have lin : avg P.w (fun i => line a b (P.q i)) = F (1/2) := by
    rw [avg_line P.w P.q P.unit, P.mean]; exact optimal.symm
  rw [← lin]
  constructor
  · intro he i hp
    have z : (∑ j, P.w j * (F (P.q j) - line a b (P.q j))) = 0 := by
      unfold avg at he
      simp_rw [mul_sub]
      rw [sum_sub_distrib, he, sub_self]
    have z' := (sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (P.nn j) (sub_nonneg.mpr (upper _ (P.valid j))))).mp z i
      (mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp z').resolve_left hp.ne')
  · intro h
    apply sum_congr rfl
    intro i _
    rcases (P.nn i).eq_or_lt with he|hp
    · simp [← he]
    · exact congrArg (P.w i * ·) (h i hp)

theorem kink {a b c d q : ℝ} (h : line a b (1/2) = line c d (1/2))
    (ne : a-b ≠ c-d) (tie : line a b q = line c d q) : q = 1/2 := by
  unfold line at h tie
  have hz : (a-b-(c-d))*(q-1/2) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ne))

theorem optimal_interval {u v : A → ℝ} {a : A} {x y t : ℝ}
    (hx : ∀ b, line (u b) (v b) x ≤ line (u a) (v a) x)
    (hy : ∀ b, line (u b) (v b) y ≤ line (u a) (v a) y)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (b : A) :
    line (u b) (v b) (line x y t) ≤ line (u a) (v a) (line x y t) := by
  have l := mul_le_mul_of_nonneg_left (hx b) h0
  have r := mul_le_mul_of_nonneg_left (hy b) (sub_nonneg.mpr h1)
  unfold line at *
  linarith

def bits (p : ℝ) := Real.binEntropy p / Real.log 2
def info (P : Law ι) := 1 - avg P.w (fun i => bits (P.q i))
def weight (l u : ℝ) := (u-1/2)/(u-l)
def cap (l u : ℝ) := 1-line (bits l) (bits u) (weight l u)

theorem bits_symm (p : ℝ) : bits (1-p) = bits p := by
  unfold bits; rw [Real.binEntropy_one_sub]

theorem bits_half : bits (1/2) = 1 := by
  unfold bits
  rw [one_div,Real.binEntropy_two_inv,div_self (ne_of_gt (Real.log_pos (by norm_num)))]

theorem bits_zero : bits 0 = 0 := by simp [bits, Real.binEntropy_zero]

theorem bits_mono {x y : ℝ} (x0 : 0 ≤ x) (xy : x < y) (y2 : y ≤ 1/2) :
    bits x < bits y := by
  have hy : y ≤ (2:ℝ)⁻¹ := by rw [← one_div]; exact y2
  exact div_lt_div_of_pos_right
    (Real.binEntropy_strictMonoOn ⟨x0,xy.le.trans hy⟩ ⟨x0.trans xy.le,hy⟩ xy)
    (Real.log_pos (by norm_num))

theorem chord {l u x : ℝ} (l0 : 0 ≤ l) (u1 : u ≤ 1) (lu : l < u)
    (xl : l ≤ x) (xu : x ≤ u) :
    (u-x)*bits l + (x-l)*bits u ≤ (u-l)*bits x := by
  have d : 0 < u-l := by linarith
  have comb : (u-x)/(u-l)+(x-l)/(u-l) = 1 := by field_simp; ring
  have h := Real.strictConcave_binEntropy.concaveOn.2
    (show l ∈ Set.Icc (0:ℝ) 1 from ⟨l0,lu.le.trans u1⟩)
    (show u ∈ Set.Icc (0:ℝ) 1 from ⟨l0.trans lu.le,u1⟩)
    (div_nonneg (sub_nonneg.mpr xu) d.le) (div_nonneg (sub_nonneg.mpr xl) d.le) comb
  simp only [smul_eq_mul] at h
  have eq : (u-x)/(u-l)*l+(x-l)/(u-l)*u = x := by field_simp; ring
  rw [eq] at h
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold bits
  field_simp at h ⊢
  linarith

theorem threshold_upper (P : Law ι) {l u : ℝ} (l0 : 0 ≤ l) (u1 : u ≤ 1)
    (lu : l < u) (supp : ∀ i, 0 < P.w i → P.q i ∈ Set.Icc l u) :
    info P ≤ cap l u := by
  have d : 0 < u-l := by linarith
  have h : avg P.w (fun i => (u-P.q i)*bits l+(P.q i-l)*bits u)
      ≤ avg P.w (fun i => (u-l)*bits (P.q i)) :=
    avg_mono P.nn (fun i hi => chord l0 u1 lu (supp i hi).1 (supp i hi).2)
  have hm := P.mean
  unfold avg at hm h
  have f : ∀ i, P.w i*((u-P.q i)*bits l+(P.q i-l)*bits u) =
      P.w i*(u*bits l-l*bits u)+(P.w i*P.q i)*(bits u-bits l) := by intro i;ring
  have g : ∀ i, P.w i*((u-l)*bits (P.q i)) = (u-l)*(P.w i*bits (P.q i)) := by
    intro i;ring
  simp_rw [f,g] at h
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,P.unit,hm] at h
  unfold info avg cap line weight
  field_simp
  linarith

def endpointLaw (l u : ℝ) (l0 : 0 ≤ l) (lh : l ≤ 1/2)
    (hu : 1/2 ≤ u) (u1 : u ≤ 1) (lu : l < u) : Law Bool where
  w := fun b => if b then weight l u else 1-weight l u
  q := fun b => if b then l else u
  nn := by
    have d : 0 < u-l := by linarith
    intro b
    cases b
    · change 0 ≤ 1 - weight l u
      exact sub_nonneg.mpr ((div_le_iff₀ d).2 (by linarith))
    · exact div_nonneg (by linarith) d.le
  unit := by simp
  valid := by
    intro b
    cases b
    · exact ⟨by change 0 ≤ u; linarith,u1⟩
    · exact ⟨l0,by change l ≤ 1; linarith⟩
  mean := by
    have d : 0 < u-l := by linarith
    simp only [avg,Fintype.sum_bool,weight,if_true,Bool.false_eq_true,if_false]
    field_simp
    ring

theorem threshold_attained (l u : ℝ) (l0 : 0 ≤ l) (lh : l ≤ 1/2)
    (hu : 1/2 ≤ u) (u1 : u ≤ 1) (lu : l < u) :
    let P := endpointLaw l u l0 lh hu u1 lu
    info P = cap l u ∧ (∀ i, P.q i ∈ Set.Icc l u) := by
  constructor
  · simp [info,avg,endpointLaw,cap,line]
  · intro i; cases i <;> simp [endpointLaw,lu.le]

theorem degenerate (P : Law ι) (h : ∀ i, 0 < P.w i → P.q i = 1/2) :
    info P = 0 := by
  have he : avg P.w (fun i => bits (P.q i)) = avg P.w (fun _ => 1) := by
    apply sum_congr rfl
    intro i _
    rcases (P.nn i).eq_or_lt with he|hp
    · simp [← he]
    · simp only [h i hp,bits_half]
  unfold info
  rw [he, avg_const P.w P.unit, sub_self]

theorem bsc_feasible {l u p : ℝ} (p2 : p ≤ 1/2) :
    (p ∈ Set.Icc l u ∧ 1-p ∈ Set.Icc l u) ↔ max l (1-u) ≤ p := by
  simp only [Set.mem_Icc,max_le_iff]
  constructor
  · rintro ⟨⟨a,_⟩,_,b⟩; constructor <;> linarith
  · rintro ⟨a,b⟩; constructor <;> constructor <;> linarith

theorem strict_gap {l u : ℝ} (l0 : 0 ≤ l) (lh : l < 1/2)
    (hu : 1/2 < u) (u1 : u ≤ 1) (asym : l+u ≠ 1) :
    1-bits (max l (1-u)) < cap l u := by
  have d : 0 < u-l := by linarith
  have a : 0 < weight l u := div_pos (by linarith) d
  have b : 0 < 1-weight l u := sub_pos.mpr ((div_lt_iff₀ d).2 (by linarith))
  unfold cap line
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr asym) with h|h
  · rw [max_eq_right (by linarith : l ≤ 1-u), bits_symm]
    have z := bits_mono l0 (by linarith : l < 1-u) (by linarith)
    rw [bits_symm] at z
    nlinarith [mul_pos a (sub_pos.mpr z)]
  · rw [max_eq_left (by linarith : 1-u ≤ l)]
    have z := bits_mono (by linarith : 0 ≤ 1-u) (by linarith : 1-u < l) lh.le
    rw [bits_symm] at z
    nlinarith [mul_pos b (sub_pos.mpr z)]

theorem z_channel {u : ℝ} (hu : 1/2 < u) (u1 : u < 1) :
    2 * weight 0 u = 2-1/u ∧ cap 0 u = 1-bits u/(2*u) := by
  have h : 0 < u := by linarith
  unfold cap line weight
  rw [bits_zero,sub_zero]
  constructor
  · field_simp
  · field_simp; ring

end InfoAudit
