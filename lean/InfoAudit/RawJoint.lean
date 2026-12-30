import InfoAudit.Witness
noncomputable section
namespace InfoAudit.Raw
open Finset
set_option maxHeartbeats 1800000

/- An 8-bit row is represented by its set of failed indices. Equal bit strings
   from distinct latent blocks are merged before any measurement is taken. -/
abbrev Row := Finset (Fin 8)
def s₀ : Row := {0,1,2,3}
def s₁ : Row := {0,1,2,4}
def s₂ : Row := {0,1,2,5}
def s₃ : Row := {0,1,2,6}
def s₄ : Row := {0,1,2,7}
def label (s : Row) : ℕ × ℕ :=
  if s=s₀ then (50,0) else if s=s₁ then (0,50) else if s=s₂ then (9,2)
  else if s=s₃ then (2,9) else (5,5)
def lossN (w : Bool) (s : Row) := if w then (label s).1 else (label s).2
def mult (w : Bool) (s b : Row) : ℕ :=
  if (s.card+b.card)%2=0 then lossN w s else 50-lossN w s
def rows (w : Bool) (b : Row) : ℕ :=
  ∑ s ∈ layer4, if b ⊆ s then mult w s b else 0
def joint (w : Bool) (b : Row) : ℝ := (rows w b : ℝ)/28000

theorem label_range (s : Row) :
    label s=(50,0) ∨ label s=(0,50) ∨ label s=(9,2) ∨ label s=(2,9) ∨ label s=(5,5) := by
  unfold label;split_ifs <;> simp

theorem mult_real (w : Bool) (s b : Row) :
    (mult w s b:ℝ) = copies s b 25 (lossN w s) := by
  have lim : lossN w s ≤ 50 := by
    unfold lossN
    rcases label_range s with h|h|h|h|h <;> rw [h] <;> cases w <;> decide
  unfold copies mult
  rcases Nat.even_or_odd (s.card+b.card) with h|h
  · rw [if_pos (Nat.even_iff.mp h),h.neg_one_pow];ring
  · rw [if_neg (by rw [Nat.odd_iff.mp h];decide : (s.card+b.card)%2≠0),h.neg_one_pow,Nat.cast_sub lim]
    push_cast;ring

def fail (P : Row → ℝ) (t : Row) :=
  ∑ b : Row, if t ⊆ b then P b else 0

theorem raw_fail (w : Bool) (t : Row) :
    fail (joint w) t=(∑ s ∈ layer4, miss s t 25 (lossN w s))/28000 := by
  have e (b : Row) :
      (if t ⊆ b then joint w b else 0) =
      (∑ s ∈ layer4, if t ⊆ b ∧ b ⊆ s then copies s b 25 (lossN w s) else 0)/28000 := by
    by_cases h : t ⊆ b
    · rw [if_pos h,joint,rows,Nat.cast_sum]
      congr 1
      apply sum_congr rfl
      intro s _
      by_cases u : b ⊆ s
      · rw [if_pos u,if_pos ⟨h,u⟩,mult_real]
      · rw [if_neg u,if_neg (fun e => u e.2),Nat.cast_zero]
    · simp only [h,false_and,if_false,sum_const_zero,zero_div]
  unfold fail
  simp_rw [e]
  rw [← sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [←sum_filter]
  have z : univ.filter (fun b : Row => t ⊆ b ∧ b ⊆ s) = Finset.Icc t s := by
    ext; simp
  rw [z];rfl

theorem joint_prob (w : Bool) : (∀ b, 0 ≤ joint w b) ∧ ∑ b, joint w b=1 := by
  refine ⟨fun b => by unfold joint; positivity,?_⟩
  have h := raw_fail w ∅
  rw [(eight_four (fun s => (lossN w s:ℝ))).1] at h
  norm_num [fail] at h
  exact h

theorem row_total (w : Bool) : ∑ b, rows w b=28000 := by
  have e := (joint_prob w).2
  unfold joint at e
  rw [←sum_div,div_eq_iff (by norm_num : (28000:ℝ)≠0),one_mul,←Nat.cast_sum] at e
  exact_mod_cast e

theorem blind (t : Row) (ht : t.card < 4) :
    fail (joint true) t=fail (joint false) t := by
  rw [raw_fail,raw_fail,(eight_four (fun s => (lossN true s:ℝ))).2.1 t ht,
      (eight_four (fun s => (lossN false s:ℝ))).2.1 t ht]

/-- Full joint cylinder, with failures F and successes S. -/
def cyl (P : Row → ℝ) (F S : Row) :=
  ∑ b : Row, if F ⊆ b ∧ Disjoint S b then P b else 0

theorem split_cyl (P : Row → ℝ) (F S : Row) (i : Fin 8) :
    cyl P F (insert i S) = cyl P F S - cyl P (insert i F) S := by
  unfold cyl
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  simp only [disjoint_insert_left,insert_subset_iff]
  by_cases a : F ⊆ b <;> by_cases c : Disjoint S b <;> by_cases d : i ∈ b <;> simp [a,c,d]

theorem all_marginals (F S : Row) (h : F.card+S.card < 4) :
    cyl (joint true) F S=cyl (joint false) F S := by
  induction S using Finset.induction_on generalizing F with
  | empty => simpa [cyl,fail] using blind F (by simpa using h)
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [split_cyl,split_cyl,ih F (by omega),ih (insert i F) (by
      have t := card_insert_le i F
      omega)]

theorem action_loss (w : Bool) (s : Row) (hs : s ∈ layer4) :
    fail (joint w) s=(lossN w s:ℝ)/28000 := by
  rw [raw_fail,(eight_four (fun b => (lossN w b:ℝ))).2.2 s hs]

end InfoAudit.Raw
