import InfoAudit.Channels

/- T4. Projection counts, payoff reduction, thresholds and asymmetric constructions. -/
noncomputable section
namespace InfoAudit
open Set

/-- Natural bit masks. All finite counts use kernel reduction. -/
def ones3 (b : Fin 8) : Nat := b.val % 2 + (b.val / 2)%2 + (b.val/4)%2
def agrees (x y mask : Fin 8) := (x.val &&& mask.val) = (y.val &&& mask.val)
instance (x y mask : Fin 8) : Decidable (agrees x y mask) := by
  unfold agrees; infer_instance

def completions (mask y : Fin 8) (parity : Nat) : Nat :=
  ((Finset.univ : Finset (Fin 8)).filter fun x =>
    agrees x y mask ∧ ones3 x % 2 = parity).card

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem parity_projection :
    ∀ mask y : Fin 8, ones3 mask < 3 →
      completions mask y 0 = completions mask y 1 := by
  decide +kernel

def counts (m : Fin 256) : Nat × Nat × Nat :=
  (ones3 ⟨m.val % 8, Nat.mod_lt _ (by decide)⟩,
   ones3 ⟨(m.val / 8) % 8, Nat.mod_lt _ (by decide)⟩,
   (m.val/64)%2+(m.val/128)%2)

def numberOf (full : Bool) (j : Nat) : Nat :=
  ((Finset.univ : Finset (Fin 256)).filter fun m =>
    let t := counts m
    t.1+t.2.1+t.2.2 = 4 ∧ t.2.2 = j ∧ decide (max t.1 t.2.1 = 3) = full).card

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem five_counts :
    numberOf true 0 = 6 ∧ numberOf true 1 = 4 ∧
    numberOf false 0 = 9 ∧ numberOf false 1 = 36 ∧ numberOf false 2 = 15 := by
  decide +kernel

def risk (g u v q : ℝ) := (g/4)*min (u*q) (min (v*(1-q)) g)

theorem compromise_dominates (g : ℝ) (g0 : 0 ≤ g) (g2 : g ≤ 1/2) :
    g/4 ≤ 1/8 ∧ g*g/4 ≤ g/8 ∧ g*g/4 ≤ 1/16 := by
  constructor
  · linarith
  have h := mul_le_mul_of_nonneg_left g2 g0
  constructor <;> nlinarith

/-- Incomplete triples give independent fair bits. These are all failure rates. -/
theorem partial_failure (g : ℝ) (j : ℕ) (hj : j ≤ 2) :
    (g^j*(1/2:ℝ)^(4-j)) ∈ ({1/16,g/8,g*g/4} : Set ℝ) := by
  interval_cases j
  · exact Or.inl (by norm_num)
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inr (by rw [Set.mem_singleton_iff];ring))

theorem best_risk (g u v q : ℝ) (g0 : 0 ≤ g) :
    risk g u v q = min (g/4*(u*q)) (min (g/4*(v*(1-q))) (g*g/4)) := by
  unfold risk
  have aux : ∀ a b : ℝ, g/4*min a b = min (g/4*a) (g/4*b) := by
    intro a b
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ g/4))]
    · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ g/4))]
  rw [aux,aux,show g/4*g = g*g/4 by ring]

theorem stable {g u v q : ℝ} (g0 : 0 < g) (u0 : 0 < u) (v0 : 0 < v) :
    risk g u v q = g/4*g ↔ q ∈ Icc (g/u) (1-g/v) := by
  unfold risk
  rw [mul_right_inj' (show g/4 ≠ 0 by positivity),mem_Icc,div_le_iff₀ u0]
  have h : q ≤ 1-g/v ↔ g ≤ v*(1-q) := by
    rw [le_sub_comm, div_le_iff₀ v0]; constructor <;> intro hp <;> linarith
  rw [h,mul_comm q u]
  constructor
  · intro h'
    have hh : g ≤ min (u*q) (min (v*(1-q)) g) := h'.ge
    exact ⟨(le_min_iff.mp hh).1,(le_min_iff.mp (le_min_iff.mp hh).2).1⟩
  · rintro ⟨a,b⟩
    rw [min_eq_right b,min_eq_right a]

theorem realize_interval {l u g : ℝ} (g0 : 0 < g)
    (gl : g ≤ l) (gu : g ≤ 1-u) (q : ℝ) :
    let a := g/l
    let b := g/(1-u)
    a ∈ Ioc (0:ℝ) 1 ∧ b ∈ Ioc (0:ℝ) 1 ∧
    (risk g a b q = g/4*g ↔ q ∈ Icc l u) := by
  have l0 := g0.trans_le gl
  have u0 := g0.trans_le gu
  refine ⟨⟨div_pos g0 l0,(div_le_iff₀ l0).2 (by linarith)⟩,
    ⟨div_pos g0 u0,(div_le_iff₀ u0).2 (by linarith)⟩,?_⟩
  rw [stable g0 (div_pos g0 l0) (div_pos g0 u0),
    show g/(g/l)=l by field_simp,show 1-g/(g/(1-u))=u by field_simp;ring]

theorem edge_interval {u q : ℝ} (hu : 1/2 < u) (u1 : u < 1)
    (_hq : q ∈ Icc (0:ℝ) 1) :
    risk (1/2) ((1-u)/u) 1 q = (1/2:ℝ)/4*((1-u)/u*q) ↔ q ≤ u := by
  have u0 : 0 < u := by linarith
  unfold risk
  rw [mul_right_inj' (show (1/2:ℝ)/4 ≠ 0 by norm_num),min_eq_left_iff,
    le_min_iff,one_mul,div_mul_eq_mul_div,div_le_iff₀ u0,div_le_iff₀ u0]
  constructor
  · intro h;linarith [h.1]
  · intro h;constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u1.le)]

def PF (g p : ℝ) := 1-risk g 1 1 p

theorem parity_bsc {p : ℝ} (g : ℝ) (ph : p ≤ 1/2) :
    sym (PF g) p = 1-g/4*min p g := by
  unfold sym PF risk
  simp only [one_mul,sub_sub_cancel,← min_assoc]
  rw [min_eq_left (by linarith : p ≤ 1-p),min_eq_right (by linarith : p ≤ 1-p)]
  ring

theorem parity_bec {g : ℝ} (g0 : 0 ≤ g) (g2 : g ≤ 1/2) (e : ℝ) :
    erase (PF g) e = 1-g/4*g*e := by
  have a : PF g (1/2) = 1-g/4*g := by
    unfold PF risk
    rw [one_mul,one_mul,show (1:ℝ)-1/2=1/2 by norm_num,min_eq_right g2,min_eq_right g2]
  have b : PF g 0 = 1 := by
    unfold PF risk
    rw [mul_zero, min_eq_left (show (0:ℝ) ≤ min (1*(1-0)) g by exact le_min (by norm_num) g0)]
    ring
  have c : PF g 1 = 1 := by
    unfold PF risk
    rw [sub_self,mul_zero,min_eq_left g0,min_eq_right (by norm_num : (0:ℝ) ≤ 1*1)]
    ring
  unfold erase;rw [a,b,c];ring

theorem crossing_unique {x y g : ℝ} (hx : 0 < x) (hy : 0 < y)
    (x1 : x ≤ 1) (y1 : y ≤ 1)
    (ex : bits x/x = 1/g) (ey : bits y/y = 1/g) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · linarith [entropy_ratio hx h y1]
  · exact h
  · linarith [entropy_ratio hy h x1]

/-- A block with all outside bits set cannot miss another k-set. -/
theorem distinct_hit {α : Type} (s t : Finset α) (eq : s.card = t.card)
    (ne : s ≠ t) : ∃ i ∈ t, i ∉ s := by
  classical
  by_contra! h
  have sub : t ⊆ s := fun i hi => h i hi
  exact ne (Finset.eq_of_subset_of_card_le sub eq.le).symm

theorem masked_loss {α : Type} [Fintype α] [DecidableEq α] (k : α → ℕ) (t : α) :
    (∑ s, if s = t then k s else 0) = k t := by simp

def lowRisk (p : ℝ) := min (50*p) (min (2+7*p) 5)
theorem five_lines {p : ℝ} (hp : p ≤ 1/2) :
    min (min (line 50 0 p) (line 0 50 p))
      (min (min (line 9 2 p) (line 2 9 p)) (line 5 5 p)) = lowRisk p := by
  unfold line lowRisk
  rw [min_eq_left (show p*50+(1-p)*0 ≤ p*0+(1-p)*50 by linarith),
      min_eq_left (show p*9+(1-p)*2 ≤ p*2+(1-p)*9 by linarith)]
  congr 1
  · ring
  · congr 1 <;> ring

/-- Pure integer sign witnesses for h(k/n) > a/b or the reverse. -/
theorem entropy_signs :
    (1:ℕ)^1 * 2047^2047 * 2^10 < 2048^2048 ∧
    43^43 < (2:ℕ)^2 * 41^41 * 2^20 ∧
    (3:ℕ)^3 * 2^3 < 4^4 ∧
    7^7 < (3:ℕ)^3 * 4^4 * 2^7 := by
  decide +kernel

end InfoAudit
