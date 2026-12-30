import InfoAudit.Local

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

def zeroInfo (F : ℝ → ℝ) : Set ℝ := {r | ∃ (ι : Type) (_ : Fintype ι) (P : Law ι),
    avg P.w (fun i => F (P.q i))=F (1/2) ∧ info P=r}

theorem exact_capacity (F : ℝ → ℝ) {a b l u : ℝ} (l0 : 0 ≤ l) (lh : l ≤ 1/2)
    (hu : 1/2 ≤ u) (u1 : u ≤ 1) (lu : l < u)
    (upper : ∀ q ∈ Icc (0:ℝ) 1, line a b q ≤ F q)
    (cell : ∀ q ∈ Icc (0:ℝ) 1, Active F a b q ↔ q ∈ Icc l u) :
    IsGreatest (zeroInfo F) (cap l u) := by
  have top := (cell (1/2) (by norm_num)).mpr ⟨lh,hu⟩
  constructor
  · let P := endpointLaw l u l0 lh hu u1 lu
    obtain ⟨e,s⟩ := threshold_attained l u l0 lh hu u1 lu
    refine ⟨Bool,inferInstance,P,?_,e⟩
    exact (zero_gain P F a b top upper).mpr fun i _ => (cell _ (P.valid i)).mpr (s i)
  rintro r ⟨ι,inst,P,hp,rfl⟩
  apply threshold_upper P l0 u1 lu
  intro i h
  exact (cell _ (P.valid i)).mp ((zero_gain P F a b top upper).mp hp i h)

theorem exact_bsc_capacity {l u : ℝ} (l0 : 0 ≤ l) (lh : l ≤ 1/2)
    (hu : 1/2 ≤ u) :
    IsGreatest {r | ∃ p ∈ Icc (0:ℝ) (1/2), p ∈ Icc l u ∧ 1-p ∈ Icc l u ∧
      r=1-bits p} (1-bits (max l (1-u))) := by
  have h : max l (1-u) ≤ 1/2 := max_le lh (by linarith)
  have k : 0 ≤ max l (1-u) := l0.trans (le_max_left _ _)
  constructor
  · have t := (bsc_feasible (l:=l) (u:=u) h).mpr le_rfl
    exact ⟨_,⟨k,h⟩,t.1,t.2,rfl⟩
  rintro r ⟨p,⟨_,ph⟩,a,b,rfl⟩
  rcases ((bsc_feasible ph).mp ⟨a,b⟩).eq_or_lt with e|e
  · rw [e]
  exact sub_le_sub_left (bits_mono k e ph).le _

theorem zero_at_kink (F : ℝ → ℝ) {a b c d : ℝ}
    (l : Active F a b (1/2)) (r : Active F c d (1/2)) (ne : a-b≠c-d)
    (L : ∀ q ∈ Icc (0:ℝ) 1, line a b q ≤ F q)
    (R : ∀ q ∈ Icc (0:ℝ) 1, line c d q ≤ F q) :
    zeroInfo F = {0} := by
  ext t
  constructor
  · rintro ⟨ι,inst,P,hp,rfl⟩
    apply degenerate
    intro i h
    have x := (zero_gain P F a b l L).mp hp i h
    have y := (zero_gain P F c d r R).mp hp i h
    unfold Active at l r x y
    exact kink (l.symm.trans r) ne (x.symm.trans y)
  · intro h
    have e : t=0 := h
    let P : Law Unit := {
      w := fun _ => 1, q := fun _ => 1/2, nn := fun _ => zero_le_one,
      unit := by simp, valid := fun _ => by norm_num, mean := by simp [avg] }
    exact ⟨Unit,inferInstance,P,avg_const P.w P.unit (F (1/2)),
      (degenerate P (fun _ _ => rfl)).trans e.symm⟩

theorem zero_example :
    (1/2:ℝ)<1 ∧ cap (1/2) 1=0 ∧ 1-bits (max (1/2) (1-1))=0 := by
  unfold cap line weight
  rw [bits_half,max_eq_left (by norm_num : (1:ℝ)-1 ≤ 1/2),bits_half]
  norm_num

end InfoAudit
