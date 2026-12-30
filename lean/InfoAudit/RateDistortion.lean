import InfoAudit.Attainment

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

variable {A : Type} [Fintype A]

abbrev Box (A : Type) := (A → UnitR) × (A → UnitR)
def wgt (x : Box A) (a : A) : ℝ := x.1 a
def probA (x : Box A) (a : A) : ℝ := x.2 a
def region (A : Type) [Fintype A] (R : ℝ) : Set (Box A) := {x |
  (∑ a, wgt x a)=1 ∧ avg (wgt x) (probA x)=1/2 ∧
  1-avg (wgt x) (fun a => bits (probA x a)) ≤ R}

theorem region_compact (R : ℝ) : IsCompact (region A R) := by
  have c : Continuous (fun x : Box A => ∑ a, wgt x a) := by unfold wgt;fun_prop
  have d : Continuous (fun x : Box A => avg (wgt x) (probA x)) := by
    unfold avg wgt probA;fun_prop
  have e : Continuous (fun x : Box A => 1-avg (wgt x) (fun a => bits (probA x a))) := by
    unfold avg bits wgt probA;fun_prop
  exact ((isClosed_eq c continuous_const).inter
    ((isClosed_eq d continuous_const).inter (isClosed_le e continuous_const))).isCompact

def pack (P : Law A) : Box A :=
  (fun i => ⟨P.w i,P.nn i,(single_le_sum (s:=univ) (f:=P.w)
    (fun j _ => P.nn j) (mem_univ i)).trans P.unit.le⟩,
   fun i => ⟨P.q i,P.valid i⟩)

theorem pack_mem (P : Law A) {R : ℝ} (h : info P ≤ R) : pack P ∈ region A R :=
  ⟨P.unit,P.mean,h⟩

def unpack {R : ℝ} (x : Box A) (h : x ∈ region A R) : Law A :=
  ⟨wgt x,probA x,fun i => (x.1 i).property.1,h.1,fun i => (x.2 i).property,h.2.1⟩

def payoff (u v : A → ℝ) (P : Law A) :=
  avg P.w (fun i => line (u i) (v i) (P.q i))

def distortion (u v : A → ℝ) (P : Law A) :=
  avg P.w (fun i => line (1-u i) (1-v i) (P.q i))

theorem complement (u v : A → ℝ) (P : Law A) :
    payoff u v P = 1-distortion u v P := by
  have h : ∀ i, P.w i*line (1-u i) (1-v i) (P.q i) =
      P.w i-P.w i*line (u i) (v i) (P.q i) := by intro i; unfold line;ring
  unfold payoff distortion avg
  simp_rw [h]
  rw [sum_sub_distrib,P.unit];ring

theorem optimal_action [Nonempty A] (u v : A → ℝ) {R : ℝ} (hr : 0 ≤ R) :
    ∃ P : Law A, info P ≤ R ∧ ∀ Q : Law A, info Q ≤ R → payoff u v Q ≤ payoff u v P := by
  classical
  let a : A := Classical.choice inferInstance
  let P : Law A := {
    w := fun i => if i=a then 1 else 0
    q := fun _ => 1/2
    nn := by intro i;split <;> norm_num
    unit := by simp
    valid := by intro i;norm_num
    mean := by simp [avg,ite_mul] }
  have pr : info P ≤ R := (degenerate P (fun _ _ => rfl)).le.trans hr
  let f := fun x : Box A => avg (wgt x) (fun i => line (u i) (v i) (probA x i))
  have c : Continuous f := by unfold f avg line wgt probA;fun_prop
  obtain ⟨x,hx,hf⟩ := (region_compact R).exists_isMaxOn ⟨_,pack_mem P pr⟩ c.continuousOn
  exact ⟨unpack x hx,hx.2.2,fun Q hQ => hf (pack_mem Q hQ)⟩

theorem decision_frontier [Nonempty A] [DecidableEq A] (F : ℝ → ℝ) (u v : A → ℝ)
    {R : ℝ} (hr : 0 ≤ R)
    (upper : ∀ a, ∀ q ∈ Icc (0:ℝ) 1, line (u a) (v a) q ≤ F q)
    (attain : ∀ q ∈ Icc (0:ℝ) 1, ∃ a, line (u a) (v a) q = F q) :
    ∃ P : Law A, info P ≤ R ∧
    (∀ Q : Law A, info Q ≤ R → distortion u v P ≤ distortion u v Q) ∧
    avg P.w (fun i => F (P.q i)) = 1-distortion u v P ∧
    (∀ (ι : Type) [Fintype ι] (Q : Law ι), info Q ≤ R →
    avg Q.w (fun i => F (Q.q i)) ≤ 1-distortion u v P) := by
  obtain ⟨P,hp,hm⟩ := optimal_action u v hr
  have bound (ι : Type) [Fintype ι] (Q : Law ι) (hq : info Q ≤ R) :
      avg Q.w (fun i => F (Q.q i)) ≤ 1-distortion u v P := by
    obtain ⟨T,ht,hv⟩ := (rate_distortion F u v R (avg Q.w (fun i => F (Q.q i)))
      upper attain).mp ⟨ι,inferInstance,Q,hq,le_rfl⟩
    rw [←complement]
    exact hv.trans (hm T ht)
  refine ⟨P,hp,?_,le_antisymm (bound A P hp) ?_,bound⟩
  · intro Q hq
    linarith [hm Q hq,complement u v P,complement u v Q]
  · rw [←complement]
    exact avg_mono P.nn fun i _ => upper i _ (P.valid i)

end InfoAudit
