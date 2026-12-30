import InfoAudit.Family
noncomputable section
namespace InfoAudit.Blocks
open Finset
set_option maxHeartbeats 1800000

/- Success strings on two triples, then two individual success bits. A mask
   uses the same coordinates; true means selected. -/
abbrev X := Fin 8 × Fin 8 × Bool × Bool
def wt (o : Bool) (i : Fin 8) : ℝ := if ones3 i%2=o.toNat then 1/4 else 0
def ber (g : ℝ) (b : Bool) := if b then 1-g else g
def pop (w : Bool) (g : ℝ) (x : X) :=
  wt w x.1 * wt (!w) x.2.1 * ber g x.2.2.1 * ber g x.2.2.2
def skip3 (s i : Fin 8) := (s.val &&& i.val) == 0
def skip1 (b i : Bool) := !(b && i)
def skip (s x : X) : Bool :=
  skip3 s.1 x.1 && skip3 s.2.1 x.2.1 && skip1 s.2.2.1 x.2.2.1 && skip1 s.2.2.2 x.2.2.2
def N (s : X) := ones3 s.1 + ones3 s.2.1 + s.2.2.1.toNat + s.2.2.2.toNat
def failure (w : Bool) (g : ℝ) (s : X) :=
  ∑ x, if skip s x then pop w g x else 0
def cnt (o : Bool) (s : Fin 8) :=
  ∑ i : Fin 8, if skip3 s i then (if ones3 i%2=o.toNat then 1 else 0) else (0:ℕ)

set_option maxRecDepth 10000 in
theorem count3 : ∀ (o : Bool) (s : Fin 8), ones3 s ≤ 3 ∧
    cnt o s = if ones3 s=3 then (if o then 0 else 1) else 4/2^(ones3 s) := by
  decide +kernel

theorem one3 (o : Bool) (s : Fin 8) :
    (∑ i, if skip3 s i then wt o i else 0)=(cnt o s:ℝ)/4 := by
  unfold cnt wt
  rw [Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  split_ifs <;> norm_num

theorem one1 (g : ℝ) (s : Bool) :
    (∑ i, if skip1 s i then ber g i else 0)=g^s.toNat := by
  cases s <;> simp [skip1,ber]

theorem raw_product (w : Bool) (g : ℝ) (s : X) :
    failure w g s = (cnt w s.1:ℝ)/4 * ((cnt (!w) s.2.1:ℝ)/4) *
      g^(s.2.2.1.toNat+s.2.2.2.toNat) := by
  rw [←one3,←one3,pow_add,←one1,←one1,←mul_assoc]
  unfold failure
  simp only [Fintype.sum_prod_type]
  simp only [mul_assoc,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro c _
  simp only [skip,pop,Bool.and_eq_true]
  simp only [ite_mul,mul_ite,zero_mul,mul_zero,ite_and,mul_assoc]
  split_ifs <;> rfl

theorem probability (w : Bool) {g : ℝ} (hg : g ∈ Set.Icc (0:ℝ) 1) :
    (∀ x, 0 ≤ pop w g x) ∧ ∑ x, pop w g x = 1 := by
  constructor
  · intro x
    have a (s : Bool) (i : Fin 8) : 0 ≤ wt s i := by unfold wt;split <;> norm_num
    have b (i : Bool) : 0 ≤ ber g i := by cases i;exact hg.1;exact sub_nonneg.mpr hg.2
    exact mul_nonneg (mul_nonneg (mul_nonneg (a _ _) (a _ _)) (b _)) (b _)
  · have h := raw_product w g (0,0,false,false)
    have e (o : Bool) : cnt o 0=4 := by cases o <;> decide
    simpa [failure,skip,skip1,skip3,e] using h

theorem lower (s : X) (g : ℝ) (h : N s ≤ 2) :
    failure true g s=failure false g s := by
  unfold N at h
  rw [raw_product,raw_product]
  simp only [(count3 _ _).2,if_neg (by omega : ones3 s.1 ≠ 3),
    if_neg (by omega : ones3 s.2.1 ≠ 3)]

def cost (g p : ℝ) (s : X) := line (failure true g s) (failure false g s) p

theorem shape (g p : ℝ) (s : X) (h : N s=4) :
    let d := cost g p s
    d=p/8 ∨ d=p*g/4 ∨ d=(1-p)/8 ∨ d=(1-p)*g/4 ∨ d=1/16 ∨ d=g/8 ∨ d=g*g/4 := by
  have a := (count3 true s.1).1
  have b := (count3 true s.2.1).1
  have k : s.2.2.1.toNat + s.2.2.2.toNat ≤ 2 := by
    cases s.2.2.1 <;> cases s.2.2.2 <;> decide
  unfold N at h
  simp only [cost,line,raw_product,(count3 _ _).2]
  generalize ones3 s.1 = i at *
  generalize ones3 s.2.1 = j at *
  rw [add_assoc (i+j)] at h
  generalize s.2.2.1.toNat+s.2.2.2.toNat = l at *
  interval_cases i <;> interval_cases j <;> interval_cases l <;> try omega
  all_goals norm_num; ring_nf; simp

end InfoAudit.Blocks
