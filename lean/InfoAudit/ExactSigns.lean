import InfoAudit.RawGame
noncomputable section
namespace InfoAudit.Raw
open Finset
set_option maxHeartbeats 1800000

open Real Set
def natLoss (k n : ℕ) := min (50*k) (min (2*n+7*k) (5*n))
def leftN (n d : ℕ) := (n^n)^d
def rightN (k j d a : ℕ) := (k^k*j^j)^d*2^a

theorem scale_sign (k j n d a : ℕ) (hk : 0<k) (hj : 0<j) (eq : n=k+j) :
    log (leftN n d)-log (rightN k j d a)=(d*(n:ℝ)*bits (k/n)-a)*log 2 := by
  have h := integer_bridge k j n 0 hk hj eq
  simp only [pow_zero,mul_one,Nat.cast_zero,sub_zero] at h
  unfold leftN rightN
  rw [Nat.cast_mul,Nat.cast_pow (n^n),Nat.cast_pow (k^k*j^j),Nat.cast_pow 2,Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  linarith [congrArg (fun x : ℝ => d*x) h]

theorem signs (k j n d a : ℕ) (hk : 0<k) (hj : 0<j) (eq : n=k+j) :
    (leftN n d < rightN k j d a ↔ d*(n:ℝ)*bits (k/n)<a) ∧
    (rightN k j d a < leftN n d ↔ (a:ℝ)<d*(n:ℝ)*bits (k/n)) := by
  have n0 : 0<n := by omega
  have l : (0:ℝ) < leftN n d := by unfold leftN;positivity
  have r : (0:ℝ) < rightN k j d a := by unfold rightN;positivity
  have h := scale_sign k j n d a hk hj eq
  have c := Real.log_pos (by norm_num : (1:ℝ)<2)
  have u := Real.log_lt_log_iff l r
  have v := Real.log_lt_log_iff r l
  rw [Nat.cast_lt] at u v
  rw [←u,←v,←sub_neg,←sub_pos (a:=log (leftN n d)),h]
  have z (x : ℝ) : x*log 2 < 0 ↔ x<0 := by
    simpa using (show x*log 2<0*log 2 ↔ x<0 from mul_lt_mul_iff_of_pos_right c)
  rw [z,sub_neg,mul_pos_iff_of_pos_right c,sub_pos];simp

theorem test_gap (k j n : ℕ) (hk : 0<k) (hj : 0<j) (eq : n=k+j) (half : 2*k≤n) :
    (leftN n 5 < rightN k j 5 (natLoss k n) ↔ gap rawValue (k/n)<0) ∧
    (rightN k j 5 (natLoss k n) < leftN n 5 ↔ 0<gap rawValue (k/n)) := by
  have npos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have ph : (k:ℝ)/n ≤ 1/2 := (div_le_iff₀ npos).mpr (by
    have t : (2:ℝ)*k≤n := by exact_mod_cast half
    linarith)
  have e : (natLoss k n:ℝ)=n*lowRisk (k/n) := by
    unfold natLoss lowRisk
    push_cast
    rw [mul_min_of_nonneg _ _ npos.le,mul_min_of_nonneg _ _ npos.le]
    congr 1
    · field_simp
    · congr 1 <;> field_simp
  obtain ⟨l,r⟩ := signs k j n 5 (natLoss k n) hk hj eq
  rw [l,r,show rawValue=witnessReward from funext raw_envelope,e]
  push_cast
  have u := congrArg (fun x : ℝ => (n:ℝ)*x) (normalized_gap ph)
  dsimp [revGap] at u
  have z : (0:ℝ)<28000*n := by positivity
  constructor
  · have neg (x : ℝ) : 28000*n*x < 0 ↔ x<0 := by
      simpa using (show 28000*n*x<28000*n*0 ↔ x<0 from mul_lt_mul_iff_of_pos_left z)
    rw [←neg (gap witnessReward (k/n))]
    constructor <;> intro h <;> linarith
  · rw [←mul_pos_iff_of_pos_left z];constructor <;> intro h <;> linarith

end InfoAudit.Raw
