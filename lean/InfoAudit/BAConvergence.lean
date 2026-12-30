import InfoAudit.BAProgress
noncomputable section
namespace InfoAudit
open Finset
set_option maxHeartbeats 1800000

open Real Filter Topology
variable {A : Type} [Fintype A]

def iterBA (β : ℝ) (x y v : A → ℝ) : ℕ → A → ℝ
  | 0 => v
  | n+1 => update β x y (iterBA β x y v n)

theorem iter_full (β : ℝ) (x y : A → ℝ) {v : A → ℝ} (hv : Full v) (n : ℕ) :
    Full (iterBA β x y v n) := by
  induction n with
  | zero => exact hv
  | succ n h => exact update_full β x y h

def Bseq (β : ℝ) (x y v : A → ℝ) (n : ℕ) := Bval β (iterBA β x y v n) x y
def primalSeq (β : ℝ) (x y v : A → ℝ) (n : ℕ) :=
  cost β (row β (iterBA β x y v n) x) (row β (iterBA β x y v n) y) x y

theorem step_sandwich (β : ℝ) (x y : A → ℝ) {v : A → ℝ} (hv : Full v) (n : ℕ) :
    Bseq β x y v (n+1) ≤ primalSeq β x y v n ∧ primalSeq β x y v n ≤ Bseq β x y v n := by
  have m := iter_full β x y hv n
  exact ⟨marginal_lower β x y (row_prob m.1 _ _) (row_prob m.1 _ _) (update_full β x y m),
    primal_upper m.1 β x y⟩

theorem finite_regret (β : ℝ) (x y : A → ℝ) {a b v : A → ℝ}
    (ha : Prob a) (hb : Prob b) (hv : Full v) (n : ℕ) :
    ↑n * (Bseq β x y v n-cost β a b x y) ≤ pot (mid a b) v := by
  have s (k : ℕ) : Bseq β x y v (k+1) ≤ Bseq β x y v k := by
    have t := step_sandwich β x y hv k
    exact t.1.trans t.2
  have h : ↑n*(Bseq β x y v n-cost β a b x y) ≤
      pot (mid a b) v-pot (mid a b) (iterBA β x y v n) := by
    induction n with
    | zero => simp [iterBA]
    | succ k ih =>
      have t := regret_step β x y ha hb (iter_full β x y hv k)
      change Bseq β x y v k-_ ≤ _ - pot _ (iterBA β x y v (k+1)) at t
      rw [Nat.cast_succ]
      linarith [s k,mul_le_mul_of_nonneg_left (s k) (Nat.cast_nonneg (α:=ℝ) k)]
  exact h.trans (sub_le_self _ (pot_nonneg (mid_prob ha hb) (iter_full β x y hv n)))

theorem ba_convergence {β : ℝ} (bp : 0 ≤ β) {x y v : A → ℝ} (hv : Full v)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ∃ J : ℝ, Tendsto (Bseq β x y v) atTop (𝓝 J) ∧
      Tendsto (primalSeq β x y v) atTop (𝓝 J) ∧
      IsGLB {z | ∃ a b, Prob a ∧ Prob b ∧ cost β a b x y=z} J := by
  have ant : Antitone (Bseq β x y v) := antitone_nat_of_succ_le fun n =>
    (step_sandwich β x y hv n).1.trans (step_sandwich β x y hv n).2
  have lb : BddBelow (Set.range (Bseq β x y v)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    have h := (iter_full β x y hv n).1
    have neg (d : A → ℝ) (hd : ∀ i, 0 ≤ d i) : log (Z β (iterBA β x y v n) d) ≤ 0 := by
      apply Real.log_nonpos (Zpos h β d).le
      apply le_trans _ h.2.le
      exact sum_le_sum fun i _ => mul_le_of_le_one_right (h.1 i)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bp) (hd i)))
    unfold Bseq Bval
    linarith [neg x hx,neg y hy]
  let J := ⨅ n, Bseq β x y v n
  have h : Tendsto (Bseq β x y v) atTop (𝓝 J) := tendsto_atTop_ciInf ant lb
  have p : Tendsto (primalSeq β x y v) atTop (𝓝 J) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h.comp (tendsto_add_atTop_nat 1)) h (fun n => (step_sandwich β x y hv n).1)
    (fun n => (step_sandwich β x y hv n).2)
  refine ⟨J,h,p,?_,?_⟩
  · rintro _ ⟨a,b,ha,hb,rfl⟩
    by_contra! bad
    have d := sub_pos.mpr bad
    obtain ⟨n,hn⟩ := exists_nat_gt (pot (mid a b) v/(J-cost β a b x y))
    have t := (div_lt_iff₀ d).mp hn
    have m : J ≤ Bseq β x y v n := ciInf_le lb _
    linarith [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) n),
      finite_regret β x y ha hb hv n]
  · intro z hz
    apply ge_of_tendsto p
    apply Eventually.of_forall
    intro n
    have u := (iter_full β x y hv n).1
    exact hz ⟨_,_,row_prob u β x,row_prob u β y,rfl⟩

end InfoAudit
