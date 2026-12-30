import InfoAudit.Reversal

import InfoAudit.Embedding
noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

/-- The envelope of the integer miss counts, before division by population size. -/
def missEnvelope (p : ℝ) :=
    min (min (line 50 0 p) (line 0 50 p))
      (min (min (line 9 2 p) (line 2 9 p)) (line 5 5 p))

def witnessReward (p : ℝ) := 1-missEnvelope p/28000

theorem flip_loss (p : ℝ) : missEnvelope (1-p)=missEnvelope p := by
  have e (a b : ℝ) : line a b (1-p)=line b a p := by unfold line;ring
  unfold missEnvelope
  simp only [e]
  rw [min_comm (line 0 50 p),min_comm (line 2 9 p)]

theorem normalized_gap {p : ℝ} (ph : p ≤ 1/2) :
    28000*gap witnessReward p=revGap p := by
  have z : missEnvelope 0=0 := by norm_num [missEnvelope,line,min_def]
  have h : missEnvelope (1/2)=5 := by norm_num [missEnvelope,line,min_def]
  have o : missEnvelope 1=0 := by simpa using (flip_loss 0).trans z
  have e : missEnvelope p = lowRisk p := five_lines ph
  unfold gap sym erase witnessReward revGap
  rw [flip_loss,e,h,z,o]
  ring

theorem witness_three :
    ∃ x y z : ℝ, 0 < x ∧ x < y ∧ y < z ∧ z < 1/2 ∧
      ∀ p ∈ Ioo (0:ℝ) (1/2), gap witnessReward p=0 ↔ p=x ∨ p=y ∨ p=z := by
  obtain ⟨x,y,z,a,b,c,d,e⟩ := exactly_three
  refine ⟨x,y,z,a,b,c,d,?_⟩
  intro p hp
  rw [←e p hp,←normalized_gap hp.2.le]
  constructor <;> intro eq <;> linarith

def layer4 := (Finset.univ : Finset (Fin 8)).powersetCard 4

theorem layer4_size : layer4.card=70 := by
  rw [layer4,card_powersetCard,card_univ,Fintype.card_fin]
  decide

theorem eight_four (a : Finset (Fin 8) → ℝ) :
    (∑ s ∈ layer4, miss s ∅ 25 (a s)) = 28000 ∧
    (∀ t : Finset (Fin 8), t.card < 4 →
      ∑ s ∈ layer4, miss s t 25 (a s) = ∑ s ∈ layer4, (Finset.Icc t s).card*(25:ℝ)) ∧
    (∀ t ∈ layer4, ∑ s ∈ layer4, miss s t 25 (a s) = a t) := by
  have h := embed layer4 4 (by decide)
    (fun _ hs => (Finset.mem_powersetCard.mp hs).2) a 25
  rw [layer4_size] at h
  exact ⟨by rw [h.1];norm_num,h.2⟩

/-- A specific refutation of monotonicity with increasing prior bias:
    under the witness losses, 1/2 is in the constant piece, 3/7 is a kink. -/
theorem bias_kink :
    lowRisk (1/2)=5 ∧ lowRisk (3/7)=5 ∧
    ∀ p : ℝ, 2/43 ≤ p → p < 3/7 → lowRisk p < 5 := by
  refine ⟨by norm_num [lowRisk,min_def],by norm_num [lowRisk,min_def],?_⟩
  intro p _ hp
  exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith : 2+7*p<5)
end InfoAudit
