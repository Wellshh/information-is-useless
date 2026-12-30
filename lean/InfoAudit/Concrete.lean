import InfoAudit.Certificate
import InfoAudit.Posterior

noncomputable section
namespace InfoAudit
def realLog : Ordered.LogSpec ℝ where
  ln := Real.log
  one := Real.log_one
  prod := fun _ _ x y => Real.log_mul x.ne' y.ne'
  mono := fun _ _ x y => Real.log_lt_log x y
  tangent := fun _ x y => Real.log_lt_sub_one_of_pos x y

theorem entropy_real (q : ℝ) : Ordered.ent realLog q = Real.binEntropy q := by
  simp only [Ordered.ent,realLog,Real.binEntropy,Real.log_inv]
  ring
theorem bits_real (q : ℝ) : Ordered.bits realLog q = bits q := by
  rw [Ordered.bits,entropy_real]
  rfl

theorem tangent_real (p t g d : ℝ) (tp : 0 < t) (th : t < 1/2)
    (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (plateau : Real.log 2 ≤ Real.binEntropy t+(Real.log (1-t)-Real.log t)*(g-t))
    (hd : d=p ∨ d=1-p ∨ d=g) :
    Real.binEntropy p ≤ Real.binEntropy t+(Real.log (1-t)-Real.log t)*(d-t) := by
  rw [←entropy_real,←entropy_real]
  rw [←entropy_real] at plateau
  exact Ordered.tangent_bound realLog p t g tp th p0 p1 plateau d hd
end InfoAudit
