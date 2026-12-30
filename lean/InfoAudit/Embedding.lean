import InfoAudit.Posterior
import Mathlib.Data.Finset.Interval

noncomputable section
namespace InfoAudit
open Finset
set_option maxHeartbeats 1500000

/- A row grouped by S has failures exactly B ⊆ S. T misses iff T ⊆ B.
   This construction applies to any nonempty fixed-cardinality layer. -/
variable {α : Type} [DecidableEq α]

def copies (s b : Finset α) (c t : ℝ) :=
  c+(-1:ℝ)^(s.card+b.card)*(t-c)

def miss (s t : Finset α) (c a : ℝ) :=
  ∑ b ∈ Finset.Icc t s, copies s b c a

omit [DecidableEq α] in
theorem valid_copies (s b : Finset α) (c t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2*c) :
    0 ≤ copies s b c t := by
  unfold copies
  rcases Nat.even_or_odd (s.card+b.card) with h|h
  · rw [h.neg_one_pow];linarith
  · rw [h.neg_one_pow];linarith

omit [DecidableEq α] in
theorem alternating_subsets {s : Finset α} (hs : s.Nonempty) :
    ∑ b ∈ s.powerset, (-1:ℝ)^b.card = 0 := by
  have h := Finset.prod_one_add (f:=fun _ : α => (-1:ℝ)) s
  simpa [prod_const,hs.card_pos.ne'] using h.symm

theorem cancel {s t : Finset α} (h : t ⊂ s) :
    ∑ b ∈ Finset.Icc t s, (-1:ℝ)^(s.card+b.card) = 0 := by
  rw [Finset.Icc_eq_image_powerset h.1,sum_image]
  · have e : (s \ t).Nonempty := Finset.sdiff_nonempty.mpr h.2
    calc
      _ = ∑ b ∈ (s \ t).powerset, (-1:ℝ)^(s.card+t.card)*(-1:ℝ)^b.card := by
        apply sum_congr rfl
        intro b hb
        have db : Disjoint t b :=
          disjoint_sdiff_self_left.symm.mono_right (mem_powerset.mp hb)
        rw [card_union_of_disjoint db,←add_assoc,pow_add]
      _ = 0 := by rw [←mul_sum,alternating_subsets e,mul_zero]
  · intro a ha b hb e
    have da : Disjoint t a := disjoint_sdiff_self_left.symm.mono_right (mem_powerset.mp ha)
    have db : Disjoint t b := disjoint_sdiff_self_left.symm.mono_right (mem_powerset.mp hb)
    ext i
    have ee := Finset.ext_iff.mp e i
    simp only [mem_union] at ee
    by_cases it : i ∈ t
    · simp [Finset.disjoint_left.mp da it,Finset.disjoint_left.mp db it]
    · simpa [it] using ee

theorem lower_blind {s t : Finset α} (h : t.card < s.card) (c a : ℝ) :
    miss s t c a = (Finset.Icc t s).card*c := by
  by_cases sub : t ⊆ s
  · have st : t ⊂ s := ⟨sub,fun z => (not_le_of_gt h) (card_le_card z)⟩
    unfold miss copies
    rw [sum_add_distrib,←sum_mul,cancel st]
    simp
  · have z : Finset.Icc t s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact sub (Subset.trans (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
    simp [miss,z]

theorem diagonal {s t : Finset α} (h : t.card=s.card) (c a : ℝ) :
    miss s t c a = if s=t then a else 0 := by
  by_cases e : s=t
  · subst t
    simp [miss,copies,←two_mul,Even.neg_one_pow (even_two_mul s.card)]
  · have z : Finset.Icc t s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have sub : t ⊆ s := Subset.trans (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      exact e (Finset.eq_of_subset_of_card_le sub h.ge).symm
    simp [miss,z,e]

theorem embed (S : Finset (Finset α)) (k : ℕ) (hk : 0 < k)
    (layer : ∀ s ∈ S, s.card=k) (a : Finset α → ℝ) (c : ℝ) :
    (∑ s ∈ S, miss s ∅ c (a s)) = S.card * (2^k*c) ∧
    (∀ t : Finset α, t.card < k →
      ∑ s ∈ S, miss s t c (a s) = ∑ s ∈ S, (Finset.Icc t s).card*c) ∧
    (∀ t ∈ S, ∑ s ∈ S, miss s t c (a s) = a t) := by
  refine ⟨?_,?_,?_⟩
  · calc
      _ = ∑ _s ∈ S, (2:ℝ)^k*c := by
        apply sum_congr rfl
        intro s hs
        rw [lower_blind (by rw [layer s hs,card_empty];exact hk),
          Finset.card_Icc_finset (empty_subset s),layer s hs]
        simp
      _ = _ := by simp
  · intro t ht
    exact sum_congr rfl fun s hs => lower_blind (by rw [layer s hs];exact ht) _ _
  · intro t ht
    calc
      _ = ∑ s ∈ S, if s=t then a s else 0 := by
        exact sum_congr rfl fun s hs => diagonal ((layer t ht).trans (layer s hs).symm) _ _
      _ = _ := by simp [ht]

end InfoAudit
