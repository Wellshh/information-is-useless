import InfoAudit.Blocks
noncomputable section
namespace InfoAudit.Blocks
open Finset
set_option maxHeartbeats 1800000

def acts := univ.filter (fun s : X => N s=4)
def a : X := (0,7,true,false)
def b : X := (7,0,true,false)
def c : X := (1,1,true,true)
theorem examples : a ∈ acts ∧ b ∈ acts ∧ c ∈ acts := by
  simp only [acts,mem_filter,mem_univ,true_and]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
theorem size : acts.card=70 := by decide +kernel

theorem types (p g : ℝ) :
    cost g p a=p*g/4 ∧ cost g p b=(1-p)*g/4 ∧ cost g p c=g*g/4 := by
  simp only [cost,line,raw_product,(count3 _ _).2]
  have h₀ : ones3 0=0 := by decide
  have h₁ : ones3 1=1 := by decide
  have h₇ : ones3 7=3 := by decide
  norm_num [a,b,c,h₀,h₁,h₇]
  all_goals constructor <;> first | ring1 | constructor <;> ring

theorem game_bound {g p : ℝ} (gp : 0 ≤ g) (gh : g ≤ 1/2)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (s : X) (hs : s ∈ acts) :
    risk g 1 1 p ≤ cost g p s := by
  rw [←complete_reduction gp gh zero_le_one zero_le_one hp,one_mul,one_mul]
  have h := shape g p s (mem_filter.mp hs).2
  unfold seven
  rcases h with h|h|h|h|h|h|h <;> rw [h] <;> simp

theorem raw_best {g p : ℝ} (gp : 0 ≤ g) (gh : g ≤ 1/2)
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    IsLeast ((fun s => cost g p s) '' (↑acts : Set X)) (risk g 1 1 p) := by
  refine ⟨?_,?_⟩
  · obtain ⟨ha,hb,hc⟩ := examples
    obtain ⟨ea,eb,ec⟩ := types p g
    rw [best_risk g 1 1 p gp,one_mul,one_mul]
    rcases min_choice (g/4*p) (min (g/4*(1-p)) (g*g/4)) with t|t
    · exact ⟨a,ha,by dsimp; rw [t,ea];ring⟩
    rw [t]
    rcases min_choice (g/4*(1-p)) (g*g/4) with u|u
    · exact ⟨b,hb,by dsimp; rw [u,eb];ring⟩
    · exact ⟨c,hc,by dsimp; rw [u,ec]⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact game_bound gp gh hp _ hs

def val (g p : ℝ) := acts.sup' ⟨a,examples.1⟩ fun s => 1-cost g p s

theorem raw_value {g p : ℝ} (gp : 0 ≤ g) (gh : g ≤ 1/2)
    (hp : p ∈ Set.Icc (0:ℝ) 1) : val g p=PF g p := by
  obtain ⟨⟨s,hs,e⟩,le⟩ := raw_best gp gh hp
  apply le_antisymm
  · apply Finset.sup'_le
    intro t ht; exact sub_le_sub_left (game_bound gp gh hp t ht) _
  · unfold PF;rw [←e]
    exact Finset.le_sup' (fun i => 1-cost g p i) hs

theorem raw_gap {g p : ℝ} (gp : 0 ≤ g) (gh : g ≤ 1/2)
    (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) : gap (val g) p = gap (PF g) p := by
  unfold gap sym erase
  rw [raw_value gp gh (p:=p) ⟨hp.1.le,by linarith [hp.2]⟩,
    raw_value gp gh (p:=1-p) ⟨by linarith [hp.2],by linarith [hp.1]⟩,
    raw_value gp gh (p:=1/2) (by norm_num),raw_value gp gh (p:=0) (by norm_num),
    raw_value gp gh (p:=1) (by norm_num)]

theorem blocks_to_one {g : ℝ} (gp : 0 < g) (gh : g < 1/2) :
    (∀ w, (∀ x, 0 ≤ pop w g x) ∧ ∑ x, pop w g x=1) ∧
    (∀ s, N s ≤ 2 → failure true g s=failure false g s) ∧ acts.card=70 ∧
    (∃! p, p ∈ Set.Ioo (0:ℝ) (1/2) ∧ gap (val g) p=0) := by
  refine ⟨fun w => probability w ⟨gp.le,by linarith⟩,fun s => lower s g,size,?_⟩
  obtain ⟨x,⟨hx,ex⟩,u⟩ := parity_unique gp gh
  refine ⟨x,⟨hx,(raw_gap gp.le gh.le hx).trans ex⟩,?_⟩
  rintro p ⟨hp,e⟩
  exact u p ⟨hp,(raw_gap gp.le gh.le hp).symm.trans e⟩
end InfoAudit.Blocks
