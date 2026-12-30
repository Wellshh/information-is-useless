import InfoAudit.Portfolios

import InfoAudit.Concrete
noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

def slope (t : ℝ) := log (1-t)-log t
def contact (g t : ℝ) := -g*log t-(1-g)*log (1-t)
def loss (g p : ℝ) := min p (min (1-p) g)

theorem contact_eq (g t : ℝ) :
    contact g t = binEntropy t + slope t*(g-t) := by
  unfold contact slope Real.binEntropy
  simp only [log_inv]
  ring

theorem contact_anti {g : ℝ} (g1 : g < 1) :
    StrictAntiOn (contact g) (Ioc 0 g) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · apply ContinuousOn.sub
    · exact continuousOn_const.mul (continuousOn_id.log fun x h => h.1.ne')
    · exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log
        fun x h => sub_ne_zero.mpr (h.2.trans_lt g1).ne')
  intro x h
  rw [interior_Ioc] at h
  have xp := h.1
  have xp' := sub_pos.mpr (h.2.trans g1)
  have d := ((Real.hasDerivAt_log xp.ne').const_mul (-g)).sub
    ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).log xp'.ne').const_mul (1-g))
  change deriv (fun u => -g*log u-(1-g)*log (1-u)) x < 0
  have de : deriv (fun u => -g*log u-(1-g)*log (1-u)) x = -g*x⁻¹-(1-g)*((0-1)/(1-x)) := d.deriv
  rw [de]
  field_simp
  linarith [h.2]

theorem contact_exists {g : ℝ} (g0 : 0 < g) (gh : g < 1/2) :
    ∃! t, t ∈ Ioo (0:ℝ) g ∧ contact g t=log 2 := by
  let x := min (g/2) (exp (-(log 2+1)/g))
  have xp : 0 < x := lt_min (by linarith) (exp_pos _)
  have xg : x < g := (min_le_left _ _).trans_lt (by linarith)
  have high : log 2 < contact g x := by
    have lx := Real.log_le_log xp (show x ≤ exp (-(log 2+1)/g) from min_le_right _ _)
    rw [Real.log_exp,le_div_iff₀ g0] at lx
    have lm := Real.log_nonpos (by linarith : 0 ≤ 1-x) (by linarith)
    unfold contact
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1-g) lm]
  have low : contact g g < log 2 := by
    rw [contact_eq,sub_self,mul_zero,add_zero]
    exact Real.binEntropy_lt_log_two.mpr (by rw [← one_div];linarith)
  have con : ContinuousOn (fun u => contact g u-log 2) (Icc x g) := by
    unfold contact
    refine ((continuousOn_const.mul (continuousOn_id.log ?_)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log ?_))).sub
        continuousOn_const
    · intro u h;exact (xp.trans_le h.1).ne'
    · intro u h;exact sub_ne_zero.mpr (by change (1:ℝ) ≠ u;linarith [h.2])
  obtain ⟨t,ht,e⟩ := interior_root xg.le con (sub_pos.mpr high) (sub_neg.mpr low)
  have eq := sub_eq_zero.mp e
  have tp := xp.trans ht.1
  refine ⟨t,⟨⟨tp,ht.2⟩,eq⟩,?_⟩
  intro y hy
  exact (contact_anti (g:=g) (by linarith)).injOn ⟨hy.1.1,hy.1.2.le⟩
    ⟨tp,ht.2.le⟩ (hy.2.trans eq.symm)

theorem contact_product {g t : ℝ} (tp : 0 < t) (t1 : t < 1) :
    contact g t=log 2 ↔ t^g*(1-t)^(1-g)=1/2 := by
  have tu : 0 < 1-t := by linarith
  rw [← Real.log_injOn_pos.eq_iff (show t^g*(1-t)^(1-g) ∈ Ioi (0:ℝ) by
    exact mul_pos (Real.rpow_pos_of_pos tp _) (Real.rpow_pos_of_pos tu _))
    (show (1/2:ℝ) ∈ Ioi (0:ℝ) by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow tp,Real.log_rpow tu,
    one_div,Real.log_inv]
  unfold contact
  constructor <;> intro h <;> linarith

variable {ι : Type} [Fintype ι]

def riskAvg (P : Law ι) (g : ℝ) := avg P.w fun i => loss g (P.q i)

theorem frontier_bound (P : Law ι) {t g : ℝ} (tp : 0 < t) (th : t < 1/2)
    (h : log 2 ≤ contact g t) :
    (1-info P)*log 2 ≤ binEntropy t+slope t*(riskAvg P g-t) := by
  rw [contact_eq] at h
  have b (i : ι) :
      bits (P.q i)*log 2 ≤ binEntropy t+slope t*(loss g (P.q i)-t) := by
    unfold bits
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    apply tangent_real _ _ _ _ tp th (P.valid i).1 (P.valid i).2 h
    unfold loss
    rcases min_choice (P.q i) (min (1-P.q i) g) with e|e
    · exact Or.inl e
    · rw [e];exact Or.inr (min_choice _ _)
  have z := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (b i) (P.nn i)
  have e : ∀ i, P.w i*(binEntropy t+slope t*(loss g (P.q i)-t)) =
      P.w i*(binEntropy t-slope t*t)+(P.w i*loss g (P.q i))*slope t := by intro i;ring
  simp_rw [e,←mul_assoc] at z
  rw [sum_add_distrib,←sum_mul,←sum_mul,←sum_mul,P.unit] at z
  unfold info riskAvg avg
  linarith

def share (t w : ℝ) (tp : 0 ≤ t) (th : t ≤ 1/2) (hw : w ∈ Icc (0:ℝ) 1) :
    Law (Option Bool) where
  w := fun i => if i.isSome then w/2 else 1-w
  q := fun i => match i with | none => 1/2 | some true => t | some false => 1-t
  nn := by
    intro i
    cases i <;> simp <;> linarith [hw.1,hw.2]
  unit := by simp [Fintype.sum_option];ring
  valid := by
    rintro (_|(_|_)) <;> constructor <;> dsimp <;> linarith
  mean := by simp [avg,Fintype.sum_option];ring

theorem share_value {t g w : ℝ} (tp : 0 ≤ t) (th : t ≤ 1/2)
    (hw : w ∈ Icc (0:ℝ) 1) (tg : t ≤ g) (gh : g ≤ 1/2) :
    info (share t w tp th hw)=w*(1-bits t) ∧
    riskAvg (share t w tp th hw) g=g-w*(g-t) := by
  have a : loss g (1/2) = g := by
    unfold loss
    rw [min_eq_right (by linarith : g ≤ 1-1/2),min_eq_right gh]
  have b : loss g t=t := min_eq_left (le_min (by linarith) tg)
  have c : loss g (1-t)=t := by
    unfold loss
    rw [sub_sub_cancel,min_eq_left tg,min_eq_right (by linarith : t ≤ 1-t)]
  constructor
  · simp only [share,info,avg,Fintype.sum_option,Fintype.sum_bool,Option.isSome_none,
      Option.isSome_some,Bool.false_eq_true,if_false,if_true,bits_half,bits_symm]
    ring
  · simp only [share,riskAvg,avg,Fintype.sum_option,Fintype.sum_bool,Option.isSome_none,
      Option.isSome_some,Bool.false_eq_true,if_false,if_true,a,b,c]
    ring

theorem optimal_segment (P : Law ι) {t g w : ℝ} (tp : 0 < t) (th : t < 1/2)
    (cert : log 2 ≤ contact g t) (touch : w=1 ∨ contact g t=log 2)
    (budget : info P ≤ w*(1-bits t)) :
    g-w*(g-t) ≤ riskAvg P g := by
  have z := frontier_bound P tp th cert
  have l2 : 0 < log 2 := Real.log_pos (by norm_num)
  have s : 0 < slope t := sub_pos.mpr (Real.log_lt_log tp (by linarith))
  have scale : bits t*log 2=binEntropy t := div_mul_cancel₀ _ l2.ne'
  have h : (1-w*(1-bits t))*log 2 = binEntropy t+slope t*(g-w*(g-t)-t) := by
    rcases touch with h|h
    · rw [h];linarith
    · rw [contact_eq] at h
      linarith [congrArg (fun x : ℝ => w*x) scale,congrArg (fun x : ℝ => (1-w)*x) h]
  apply le_of_mul_le_mul_left _ s
  linarith [mul_le_mul_of_nonneg_right budget l2.le]

end InfoAudit
