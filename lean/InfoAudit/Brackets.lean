import InfoAudit.ExactSigns
noncomputable section
namespace InfoAudit.Raw
open Finset
set_option maxHeartbeats 1800000

open Set
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem exact_brackets :
    0 < gap rawValue (4/1509) ∧ gap rawValue (5/1886) < 0 ∧
    gap rawValue (259/1725) < 0 ∧ 0 < gap rawValue (362/2411) ∧
    0 < gap rawValue (843/2042) ∧ gap rawValue (1139/2759) < 0 := by
  have a := (test_gap 4 1505 1509 (by decide) (by decide) rfl (by decide)).2.mp (by decide +kernel)
  have b := (test_gap 5 1881 1886 (by decide) (by decide) rfl (by decide)).1.mp (by decide +kernel)
  have c := (test_gap 259 1466 1725 (by decide) (by decide) rfl (by decide)).1.mp (by decide +kernel)
  have d := (test_gap 362 2049 2411 (by decide) (by decide) rfl (by decide)).2.mp (by decide +kernel)
  have e := (test_gap 843 1199 2042 (by decide) (by decide) rfl (by decide)).2.mp (by decide +kernel)
  have f := (test_gap 1139 1620 2759 (by decide) (by decide) rfl (by decide)).1.mp (by decide +kernel)
  push_cast at a b c d e f
  exact ⟨a,b,c,d,e,f⟩

theorem tight_roots :
    ∃ x y z : ℝ, x ∈ Ioo (4/1509:ℝ) (5/1886) ∧ y ∈ Ioo (259/1725:ℝ) (362/2411) ∧
      z ∈ Ioo (843/2042:ℝ) (1139/2759) ∧
      (∀ p ∈ Ioo (0:ℝ) (1/2), gap rawValue p=0 ↔ p=x ∨ p=y ∨ p=z) ∧
      (∀ p ∈ Ioo 0 x, 0 < gap rawValue p) ∧ (∀ p ∈ Ioo x y, gap rawValue p < 0) ∧
      (∀ p ∈ Ioo y z, 0 < gap rawValue p) ∧ (∀ p ∈ Ioo z (1/2), gap rawValue p < 0) := by
  obtain ⟨x,y,z,⟨x0,x1⟩,⟨y0,y1⟩,⟨z0,z1⟩,u,v,w,h,i,j,k⟩ := strict_reversals
  obtain ⟨a,b,c,d,e,f⟩ := exact_brackets
  refine ⟨x,y,z,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,h,i,j,k⟩
  · rcases lt_trichotomy x (4/1509) with l|l|l
    · linarith [i _ ⟨l,by linarith⟩]
    · rw [l] at u;linarith
    · exact l
  · rcases lt_trichotomy x (5/1886) with l|l|l
    · exact l
    · rw [l] at u;linarith
    · linarith [h _ ⟨by norm_num,l⟩]
  · rcases lt_trichotomy y (259/1725) with l|l|l
    · linarith [j _ ⟨l,by linarith⟩]
    · rw [l] at v;linarith
    · exact l
  · rcases lt_trichotomy y (362/2411) with l|l|l
    · exact l
    · rw [l] at v;linarith
    · linarith [i _ ⟨by linarith,l⟩]
  · rcases lt_trichotomy z (843/2042) with l|l|l
    · linarith [k _ ⟨l,by norm_num⟩]
    · rw [l] at w;linarith
    · exact l
  · rcases lt_trichotomy z (1139/2759) with l|l|l
    · exact l
    · rw [l] at w;linarith
    · linarith [j _ ⟨by linarith,l⟩]
  · intro p hp
    refine ⟨?_,by rintro (rfl|rfl|rfl) <;> assumption⟩
    intro t
    by_contra! no
    rcases lt_or_gt_of_ne no.1 with a'|a'
    · exact (h p ⟨hp.1,a'⟩).ne' t
    rcases lt_or_gt_of_ne no.2.1 with b'|b'
    · exact (i p ⟨a',b'⟩).ne t
    rcases lt_or_gt_of_ne no.2.2 with c'|c'
    · exact (j p ⟨b',c'⟩).ne' t
    · exact (k p ⟨c',hp.2⟩).ne t

end InfoAudit.Raw
