import InfoAudit.Frontier

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

def atRate (g R d : ℝ) :=
  (∃ P : Law (Option Bool), info P = R ∧ riskAvg P g=d) ∧
  (∀ (ι : Type) [Fintype ι] (P : Law ι), info P ≤ R → d ≤ riskAvg P g)

theorem segment_frontier {g t w : ℝ} (t0 : 0 < t) (tg : t ≤ g)
    (gh : g ≤ 1/2) (th : t < 1/2) (hw : w ∈ Icc (0:ℝ) 1)
    (cert : log 2 ≤ contact g t) (touch : w=1 ∨ contact g t=log 2) :
    atRate g (w*(1-bits t)) (g-w*(g-t)) := by
  exact ⟨⟨share t w t0.le th.le hw,share_value t0.le th.le hw tg gh⟩,
    fun _ _ P h => optimal_segment P t0 th cert touch h⟩

theorem low_rate {g t R : ℝ} (tp : 0 < t) (tg : t < g) (gh : g ≤ 1/2)
    (eq : contact g t=log 2) (hr : R ∈ Icc 0 (1-bits t)) :
    atRate g R (g-R/(1-bits t)*(g-t)) := by
  have th := tg.trans_le gh
  have b := bits_mono tp.le th le_rfl
  rw [bits_half] at b
  have r := sub_pos.mpr b
  have hw : R/(1-bits t) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hr.1 r.le,(div_le_iff₀ r).2 (by simpa using hr.2)⟩
  have v := segment_frontier tp tg.le gh th hw eq.ge (Or.inr eq)
  rw [div_mul_cancel₀ _ r.ne'] at v
  exact v

theorem high_rate {g t p : ℝ} (tp : 0 < t) (tg : t ≤ g) (gh : g ≤ 1/2)
    (eq : contact g t=log 2) (pp : 0 < p) (pt : p ≤ t) (ph : p < 1/2) :
    atRate g (1-bits p) p := by
  have pg := pt.trans tg
  have cert := (contact_anti (g:=g) (by linarith)).antitoneOn ⟨pp,pg⟩ ⟨tp,tg⟩ pt
  rw [eq] at cert
  have v := segment_frontier pp pg gh ph (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    cert (Or.inl rfl)
  simpa using v

theorem bsc_half_optimal {p : ℝ} (pp : 0 < p) (ph : p < 1/2) :
    atRate (1/2) (1-bits p) p := by
  apply high_rate (t:=1/2) (by norm_num) le_rfl le_rfl _ pp ph.le ph
  rw [contact_eq,sub_self,mul_zero,add_zero,one_div,binEntropy_two_inv]

theorem full_rate {g : ℝ} (gp : 0 ≤ g) (gh : g ≤ 1/2) : atRate g 1 0 := by
  constructor
  · have hw : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    refine ⟨share 0 1 le_rfl (by norm_num) hw,?_⟩
    simpa [bits_zero] using share_value le_rfl (by norm_num : (0:ℝ) ≤ 1/2) hw gp gh
  · intro ι i P _
    exact sum_nonneg fun j _ => mul_nonneg (P.nn j) (le_min (P.valid j).1
      (le_min (sub_nonneg.mpr (P.valid j).2) gp))

theorem payoff_formula {ι : Type} [Fintype ι] (P : Law ι) (g : ℝ) :
    avg P.w (fun i => PF g (P.q i)) = 1-g/4*riskAvg P g := by
  unfold PF risk riskAvg loss avg
  simp only [one_mul,mul_sub,mul_one,sum_sub_distrib,P.unit]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem parity_crossing {g : ℝ} (gp : 0 < g) (gh : g < 1/2) :
    ∃! p, p ∈ Ioo 0 g ∧ g*bits p=p := by
  let x := min (g/2) (exp (-(1*log 2)/g)/2)
  have xp : 0 < x := lt_min (by linarith) (by positivity)
  have xg : x < g := (min_le_left _ _).trans_lt (by linarith)
  have xt : x < exp (-(1*log 2)/g) :=
    (min_le_right _ _).trans_lt (by linarith [exp_pos (-(1*log 2)/g)])
  have h := high_edge xp (by linarith) gp (small_enough xp gp xt)
  have lo := bits_mono gp.le gh le_rfl
  rw [bits_half] at lo
  have con : Continuous (fun u => g*bits u-u) := by unfold bits;fun_prop
  obtain ⟨p,hp,he⟩ := interior_root xg.le con.continuousOn
    (by unfold diff at h;linarith) (by nlinarith)
  have pp := xp.trans hp.1
  refine ⟨p,⟨⟨pp,hp.2⟩,sub_eq_zero.mp he⟩,?_⟩
  intro y hy
  apply crossing_unique (g:=g) hy.1.1 pp (by linarith [hy.1.2]) (by linarith [hp.2])
  · rw [div_eq_div_iff hy.1.1.ne' gp.ne'];linarith [hy.2]
  · rw [div_eq_div_iff pp.ne' gp.ne'];linarith

end InfoAudit
