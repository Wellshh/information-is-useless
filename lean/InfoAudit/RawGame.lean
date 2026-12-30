import InfoAudit.RawJoint
noncomputable section
namespace InfoAudit.Raw
open Finset
set_option maxHeartbeats 1800000

theorem five :
    s₀ ∈ layer4 ∧ s₁ ∈ layer4 ∧ s₂ ∈ layer4 ∧ s₃ ∈ layer4 ∧ s₄ ∈ layer4 ∧
    label s₀=(50,0) ∧ label s₁=(0,50) ∧ label s₂=(9,2) ∧
    label s₃=(2,9) ∧ label s₄=(5,5) := by
  simp only [layer4,mem_powersetCard,subset_univ,true_and]
  decide +kernel

theorem nonempty : layer4.Nonempty := ⟨_,five.1⟩

def reward (w : Bool) (s : Row) := 1-fail (joint w) s
def best (w : Bool) := layer4.sup' nonempty (reward w)
def rawValue (p : ℝ) :=
  layer4.sup' nonempty fun s =>
    line (reward true s/best true) (reward false s/best false) p

theorem oracle (w : Bool) : best w=1 := by
  obtain ⟨a,b,_,_,_,e,f,_⟩ := five
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    unfold reward
    rw [action_loss _ i hi]
    exact sub_le_self _ (by positivity)
  · cases w
    · apply le_trans _ (Finset.le_sup' (reward false) a)
      rw [reward,action_loss false _ a];simp [lossN,e]
    · apply le_trans _ (Finset.le_sup' (reward true) b)
      rw [reward,action_loss true _ b];simp [lossN,f]

def score (p : ℝ) (s : Row) :=
  line (reward true s/best true) (reward false s/best false) p

theorem score_eq (p : ℝ) (s : Row) (hs : s ∈ layer4) :
    score p s=1-line (label s).1 (label s).2 p/28000 := by
  unfold score reward
  rw [oracle,oracle,action_loss _ _ hs,action_loss _ _ hs]
  simp only [lossN,if_true,Bool.false_eq_true,if_false,div_one,line];ring

theorem raw_envelope (p : ℝ) : rawValue p=witnessReward p := by
  change layer4.sup' nonempty (score p)=1-missEnvelope p/28000
  refine le_antisymm (Finset.sup'_le _ _ ?_) ?_
  · intro s hs
    rw [score_eq _ _ hs]
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (by norm_num)
    unfold missEnvelope
    rcases label_range s with e|e|e|e|e <;> rw [e] <;> norm_num
  · obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := five
    have k := Finset.le_sup' (score p) a
    have l := Finset.le_sup' (score p) b
    have m := Finset.le_sup' (score p) c
    have n := Finset.le_sup' (score p) d
    have o := Finset.le_sup' (score p) e
    rw [score_eq _ _ a,f] at k
    rw [score_eq _ _ b,g] at l
    rw [score_eq _ _ c,h] at m
    rw [score_eq _ _ d,i] at n
    rw [score_eq _ _ e,j] at o
    norm_num only [Nat.cast_ofNat,Nat.cast_zero] at k l m n o
    unfold missEnvelope
    simp only [min_def]
    split_ifs <;> assumption

theorem strict_signs :
    0 < gap rawValue (1/2048) ∧ gap rawValue (2/43)<0 ∧
    0 < gap rawValue (1/4) ∧ gap rawValue (3/7)<0 := by
  rw [show rawValue=witnessReward by exact funext raw_envelope]
  obtain ⟨a,b,c,d⟩ := alternating
  rw [← normalized_gap (by norm_num : (1:ℝ)/2048 ≤ 1/2)] at a
  rw [← normalized_gap (by norm_num : (2:ℝ)/43 ≤ 1/2)] at b
  rw [← normalized_gap (by norm_num : (1:ℝ)/4 ≤ 1/2)] at c
  rw [← normalized_gap (by norm_num : (3:ℝ)/7 ≤ 1/2)] at d
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem raw_to_three :
    Fintype.card Row=256 ∧ layer4.card=70 ∧
    (∀ w, (∑ b, rows w b)=28000 ∧ (∀ b, 0 ≤ joint w b) ∧
       (∑ b, joint w b)=1 ∧ best w=1) ∧
    (∀ F S : Row, F.card+S.card<4 → cyl (joint true) F S=cyl (joint false) F S) ∧
    (0 < gap rawValue (1/2048) ∧ gap rawValue (2/43)<0 ∧
    0 < gap rawValue (1/4) ∧ gap rawValue (3/7)<0) ∧
    (∃ x y z : ℝ, 0 < x ∧ x < y ∧ y < z ∧ z < 1/2 ∧
      ∀ p ∈ Set.Ioo (0:ℝ) (1/2), gap rawValue p=0 ↔ p=x ∨ p=y ∨ p=z) := by
  refine ⟨by simp [Row,Fintype.card_finset],layer4_size,
    fun w => ⟨row_total w,(joint_prob w).1,(joint_prob w).2,oracle w⟩,
    all_marginals,strict_signs,?_⟩
  rw [show rawValue=witnessReward by exact funext raw_envelope]
  exact witness_three


open Set
theorem positive_cell (g : ℝ → ℝ) (c : Continuous g) {a b p : ℝ}
    (hp : p ∈ Ioo a b) (pos : 0 < g p) (nz : ∀ t ∈ Ioo a b, g t ≠ 0) :
    ∀ t ∈ Ioo a b, 0 < g t := by
  rintro t ⟨ta,tb⟩
  by_contra! bad
  have neg := lt_of_le_of_ne bad (nz t ⟨ta,tb⟩)
  rcases le_total p t with e|e
  · obtain ⟨z,hz,eq⟩ := interior_root e c.continuousOn pos neg
    exact nz z ⟨hp.1.trans hz.1,hz.2.trans tb⟩ eq
  · obtain ⟨z,hz,eq⟩ := interior_root e c.neg.continuousOn (neg_pos.mpr neg) (neg_neg_of_pos pos)
    exact nz z ⟨ta.trans hz.1,hz.2.trans hp.2⟩ (neg_eq_zero.mp eq)

theorem strict_reversals :
    ∃ x y z : ℝ, x ∈ Ioo (1/2048:ℝ) (2/43) ∧ y ∈ Ioo (2/43:ℝ) (1/4) ∧
      z ∈ Ioo (1/4:ℝ) (3/7) ∧ gap rawValue x=0 ∧ gap rawValue y=0 ∧ gap rawValue z=0 ∧
      (∀ p ∈ Ioo 0 x, 0 < gap rawValue p) ∧ (∀ p ∈ Ioo x y, gap rawValue p < 0) ∧
      (∀ p ∈ Ioo y z, 0 < gap rawValue p) ∧ (∀ p ∈ Ioo z (1/2), gap rawValue p < 0) := by
  have c : Continuous (gap rawValue) := by
    rw [show rawValue=witnessReward from funext raw_envelope]
    unfold gap sym erase witnessReward missEnvelope line bits
    fun_prop
  obtain ⟨a,b,d,e⟩ := strict_signs
  obtain ⟨x,y,z,x0,xy,yz,zh,roots⟩ := raw_to_three.2.2.2.2.2
  obtain ⟨i,⟨i0,i1⟩,ei⟩ := interior_root (by norm_num) c.continuousOn a b
  obtain ⟨j,⟨j0,j1⟩,ej⟩ := interior_root (x:=2/43) (y:=1/4) (by norm_num)
    c.neg.continuousOn (neg_pos.mpr b) (neg_neg_of_pos d)
  obtain ⟨k,⟨k0,k1⟩,ek⟩ := interior_root (by norm_num) c.continuousOn d e
  have ix := (roots i ⟨by linarith,by linarith⟩).mp ei
  have jy := (roots j ⟨by linarith,by linarith⟩).mp (neg_eq_zero.mp ej)
  have kz := (roots k ⟨by linarith,by linarith⟩).mp ek
  have trip : i=x ∧ j=y ∧ k=z := by grind
  obtain ⟨rfl,rfl,rfl⟩ := trip
  refine ⟨i,j,k,⟨i0,i1⟩,⟨j0,j1⟩,⟨k0,k1⟩,ei,neg_eq_zero.mp ej,ek,?_,?_,?_,?_⟩
  · apply positive_cell _ c ⟨by norm_num,i0⟩ a
    rintro t ⟨lo,hi⟩ h
    rcases (roots t ⟨lo,by linarith⟩).mp h with h|h|h <;> linarith
  · have h := positive_cell _ c.neg ⟨i1,j0⟩ (neg_pos.mpr b) (by
      rintro t ⟨lo,hi⟩ h
      rcases (roots t ⟨by linarith,by linarith⟩).mp (neg_eq_zero.mp h) with h|h|h <;> linarith)
    exact fun t ht => neg_pos.mp (h t ht)
  · apply positive_cell _ c ⟨j1,k0⟩ d
    rintro t ⟨lo,hi⟩ h
    rcases (roots t ⟨by linarith,by linarith⟩).mp h with h|h|h <;> linarith
  · have h := positive_cell _ c.neg (b:=1/2) ⟨k1,by norm_num⟩ (neg_pos.mpr e) (by
      rintro t ⟨lo,hi⟩ h
      rcases (roots t ⟨by linarith,hi⟩).mp (neg_eq_zero.mp h) with h|h|h <;> linarith)
    exact fun t ht => neg_pos.mp (h t ht)
end InfoAudit.Raw
