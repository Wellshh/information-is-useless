import InfoAudit.Channels
noncomputable section
namespace InfoAudit
open Finset
set_option maxHeartbeats 1800000

/-- A finite randomized postprocessing, with the same transition law in both worlds. -/
def Garbles {X Y : Type} [Fintype X] [Fintype Y] (C : Bool → X → ℝ) (D : Bool → Y → ℝ) :=
  ∃ K : X → Y → ℝ, (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y=1) ∧
    ∀ w y, D w y=∑ x, C w x*K x y

def crossover (p : ℝ) (w y : Bool) := if y=w then 1-p else p
def erasure (e : ℝ) (w : Bool) (y : Option Bool) :=
  match y with
  | none => e
  | some a => if a=w then 1-e else 0

theorem blackwell_incomparable {p : ℝ} (hp : 0 < p) (ph : p<1/2) :
    ¬Garbles (crossover p) (erasure (bits p)) ∧
    ¬Garbles (erasure (bits p)) (crossover p) := by
  have lt := bits_mono hp.le ph le_rfl
  rw [bits_half] at lt
  have good := bsc_guess_advantage hp ph
  have d : 0 < 1-p := by linarith
  have e : 0 < 1-bits p := by linarith
  constructor
  · rintro ⟨k,nn,_,eq⟩
    have a := eq false (some true)
    have b := eq true (some true)
    simp [crossover,erasure] at a b
    have x : k true (some true)=0 := by
      by_contra bad
      linarith [mul_pos hp (lt_of_le_of_ne (nn _ _) (Ne.symm bad)),
        mul_nonneg d.le (nn false (some true))]
    have y : k false (some true)=0 := by
      by_contra bad
      linarith [mul_pos d (lt_of_le_of_ne (nn _ _) (Ne.symm bad)),
        mul_nonneg hp.le (nn true (some true))]
    rw [x,y] at b;linarith
  · rintro ⟨k,nn,one,eq⟩
    have a := eq true false
    have b := eq false true
    have c := one none
    simp [crossover,erasure,Fintype.sum_option] at a b c
    linarith [mul_nonneg e.le (nn (some true) false),mul_nonneg e.le (nn (some false) true),
      congrArg (fun z => bits p*z) c]
end InfoAudit
