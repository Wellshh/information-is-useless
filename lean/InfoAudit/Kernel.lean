import Std

/-! Exact, executable lemmas without mathlib. All reductions are checked by Lean's kernel. -/
namespace InfoAudit.Kernel

def bits3 (x : Nat) := x%2+(x/2)%2+(x/4)%2
def bits4 (x : Nat) := bits3 x+(x/8)%2

def proj (n : Nat) (pop : Nat → Nat) (mask y parity : Nat) :=
  (List.range n).countP fun x =>
    ((x &&& mask) == (y &&& mask)) && (pop x % 2 == parity)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem triples :
    ∀ m y : Fin 8, bits3 m.val < 3 →
      proj 8 bits3 m y 0 = proj 8 bits3 m y 1 ∧
      proj 8 bits3 m y 0 * 2^(bits3 m) = 4 := by
  decide +kernel

theorem quadruples :
    ∀ m y : Fin 16, bits4 m.val < 4 →
      proj 16 bits4 m y 0 = proj 16 bits4 m y 1 ∧
      proj 16 bits4 m y 0 * 2^(bits4 m) = 8 := by
  decide +kernel

def classify (m : Nat) :=
  let a := bits3 m
  let b := bits3 (m/8)
  let c := (m/64)%2+(m/128)%2
  if a+b+c == 4 then (if a==3 || b==3 then 3+c else c) else 5

def count (t : Nat) := (List.range 256).countP fun x => classify x == t

theorem sizes :
    count 0 = 9 ∧ count 1 = 36 ∧ count 2 = 15 ∧
    count 3 = 6 ∧ count 4 = 4 ∧ count 5 = 186 := by
  decide +kernel

/-- Sign test for h(k/n) versus a/n after clearing the exponent denominator. -/
def lhs (_k n _a : Nat) := n^n
def rhs (k n a : Nat) := k^k*(n-k)^(n-k)*2^a

theorem signs :
    lhs 1 2048 10 > rhs 1 2048 10 ∧
    lhs 2 43 20 < rhs 2 43 20 ∧
    lhs 1 4 3 > rhs 1 4 3 ∧
    lhs 3 7 7 < rhs 3 7 7 := by
  decide +kernel

end InfoAudit.Kernel
