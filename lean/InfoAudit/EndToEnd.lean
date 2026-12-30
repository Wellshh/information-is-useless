import InfoAudit.Brackets
noncomputable section
namespace InfoAudit.Raw
open Finset
set_option maxHeartbeats 1800000

open Set
theorem unique_oracle (s : Row) (hs : s ∈ layer4) :
    (reward true s=best true ↔ s=s₁) ∧ (reward false s=best false ↔ s=s₀) := by
  obtain ⟨_,_,_,_,_,h₀,h₁,_⟩ := five
  have ne : s₁≠s₀ := by decide
  rw [oracle,oracle,reward,reward,action_loss _ _ hs,action_loss _ _ hs]
  by_cases a : s=s₀
  · rw [a];norm_num [lossN,h₀,Ne.symm ne]
  by_cases b : s=s₁
  · subst s;norm_num [lossN,h₁,ne]
  unfold lossN label
  split_ifs <;> norm_num [a,b]

theorem row_to_reversals :
    Fintype.card Row=256 ∧ layer4.card=70 ∧
    (∀ w, (∑ b, rows w b)=28000 ∧ (∀ b, 0 ≤ joint w b) ∧
       (∑ b, joint w b)=1 ∧ best w=1) ∧
    (∀ s ∈ layer4, (reward true s=best true ↔ s=s₁) ∧
       (reward false s=best false ↔ s=s₀)) ∧
    (∀ F S : Row, F.card+S.card<4 → cyl (joint true) F S=cyl (joint false) F S) ∧
    (∀ p : ℝ, 1-(bits p+bits (1-p))/2 =
      1-(bits p*bits (1/2)+(1-bits p)*(bits 0+bits 1)/2)) ∧
    (∃ x y z : ℝ, x ∈ Ioo (4/1509:ℝ) (5/1886) ∧ y ∈ Ioo (259/1725:ℝ) (362/2411) ∧
      z ∈ Ioo (843/2042:ℝ) (1139/2759) ∧
      (∀ p ∈ Ioo (0:ℝ) (1/2), gap rawValue p=0 ↔ p=x ∨ p=y ∨ p=z) ∧
      (∀ p ∈ Ioo 0 x, 0 < gap rawValue p) ∧ (∀ p ∈ Ioo x y, gap rawValue p < 0) ∧
      (∀ p ∈ Ioo y z, 0 < gap rawValue p) ∧ (∀ p ∈ Ioo z (1/2), gap rawValue p < 0)) := by
  exact ⟨raw_to_three.1,layer4_size,raw_to_three.2.2.1,unique_oracle,
    all_marginals,matched_info,tight_roots⟩
end InfoAudit.Raw
