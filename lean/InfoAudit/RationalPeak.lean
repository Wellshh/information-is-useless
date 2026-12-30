import InfoAudit.Rational
import InfoAudit.Local
noncomputable section
namespace InfoAudit.Search
open Finset
set_option maxHeartbeats 1800000

open Real
/-- Rational certificate for the comparison at a stationary point.
    The two checks involve rational powers with natural exponents only. -/
def below (n i j : ℕ) (q : ℚ) := 0<q ∧ 1<2^i*q^n ∧ (1+q)^n<2^j
def above (n i j : ℕ) (q : ℚ) := 0<q ∧ 2^i*q^n<1 ∧ 2^j<(1+q)^n

theorem peak_checks {r s : ℝ} {n i j : ℕ} (hn : 0 < n) (hi : 0 < i)
    (hr : n*r=i) (hs : n*s=j) :
    let t := log (1+exp (-r*log 2))/log 2
    (t < s ↔ ∃ q : ℚ, below n i j q) ∧
    (s < t ↔ ∃ q : ℚ, above n i j q) ∧
    (∃ q : ℚ, below n i j q ∨ above n i j q) := by
  intro t
  let x := exp (-r*log 2)
  let y := exp (s*log 2)
  have xp : 0 < x := exp_pos _
  have yp : 0 < y := exp_pos _
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hx : (2:ℝ)^i*x^n=1 := by
    unfold x
    rw [neg_mul,exp_neg,inv_pow,←exp_nat_mul,←mul_assoc,hr,exp_nat_mul,
      exp_log (by norm_num),mul_inv_cancel₀ (by positivity)]
  have hy : y^n=2^j := by
    unfold y
    rw [←exp_nat_mul,←mul_assoc,hs,exp_nat_mul,exp_log (by norm_num)]
  have check₁ (q : ℚ) : below n i j q ↔ x<q ∧ 1+(q:ℝ)<y := by
    have u (p : 0 < (q:ℝ)) : (x<q ↔ 1<(2:ℝ)^i*q^n) := by
      rw [←pow_lt_pow_iff_left₀ xp.le p.le hn.ne',
        ←mul_lt_mul_iff_of_pos_left (by positivity : (0:ℝ)<2^i),hx]
    have v (p : 0 < (q:ℝ)) : (1+(q:ℝ)<y ↔ (1+(q:ℝ))^n<2^j) := by
      rw [←pow_lt_pow_iff_left₀ (by positivity : (0:ℝ)≤1+q) yp.le hn.ne',hy]
    constructor
    · rintro ⟨h,a,b⟩
      have p : 0<(q:ℝ) := by exact_mod_cast h
      exact ⟨(u p).mpr (by exact_mod_cast a),(v p).mpr (by exact_mod_cast b)⟩
    · rintro ⟨a,b⟩
      have p := xp.trans a
      exact ⟨by exact_mod_cast p,by exact_mod_cast (u p).mp a,by exact_mod_cast (v p).mp b⟩
  have check₂ (q : ℚ) : above n i j q ↔ 0<(q:ℝ) ∧ (q:ℝ)<x ∧ y<1+(q:ℝ) := by
    by_cases p : 0 < (q:ℝ)
    · have z : (0:ℚ)<q := by exact_mod_cast p
      have w : (q:ℝ)<x ↔ (2:ℝ)^i*q^n<1 := by
        rw [←pow_lt_pow_iff_left₀ p.le xp.le hn.ne',
          ←mul_lt_mul_iff_of_pos_left (by positivity : (0:ℝ)<2^i),hx]
      unfold above
      rw [w,
        ←pow_lt_pow_iff_left₀ yp.le (by positivity : (0:ℝ) ≤ 1+q) hn.ne',hy]
      norm_cast
    · have z : ¬(0:ℚ)<q := by exact_mod_cast p
      simp [above,z,p]
  have lo : t<s ↔ ∃ q : ℚ, below n i j q := by
    have z : t<s ↔ 1+x<y := by
      unfold t y x
      rw [div_lt_iff₀ l2,Real.log_lt_iff_lt_exp (by positivity)]
    rw [z]
    constructor
    · intro a
      obtain ⟨q,b,c⟩ := exists_rat_btwn (show x<y-1 by linarith)
      exact ⟨q,(check₁ q).mpr ⟨b,by linarith⟩⟩
    · rintro ⟨q,h⟩
      obtain ⟨a,b⟩ := (check₁ q).mp h
      linarith
  have ge : s<t ↔ ∃ q : ℚ, above n i j q := by
    have z : s<t ↔ y<1+x := by
      unfold t y x
      rw [lt_div_iff₀ l2,Real.lt_log_iff_exp_lt (by positivity)]
    rw [z]
    constructor
    · intro a
      obtain ⟨q,b,c⟩ := exists_rat_btwn (show max 0 (y-1)<x by exact max_lt xp (by linarith))
      obtain ⟨u,v⟩ := max_lt_iff.mp b
      exact ⟨q,(check₂ q).mpr ⟨u,c,by linarith⟩⟩
    · rintro ⟨q,h⟩
      obtain ⟨_,a,b⟩ := (check₂ q).mp h
      linarith
  refine ⟨lo,ge,?_⟩
  rcases lt_or_gt_of_ne (no_stationary_contact hn hi hr hs) with h|h
  · obtain ⟨q,hq⟩ := lo.mp h
    exact ⟨q,Or.inl hq⟩
  · obtain ⟨q,hq⟩ := ge.mp h
    exact ⟨q,Or.inr hq⟩
end InfoAudit.Search
