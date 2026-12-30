import InfoAudit.Reduction

noncomputable section
namespace InfoAudit
open Set Finset Real
set_option maxHeartbeats 1500000

variable {ι : Type} [Fintype ι]
/-- A finite mixture on a scalar rate axis can be replaced by at most two
    of its members, preserving rate and weakly increasing reward. -/
theorem two_rates (w r v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i=1) :
    ∃ i j : ι, ∃ t ∈ Icc (0:ℝ) 1, line (r i) (r j) t=avg w r ∧
      avg w v ≤ line (v i) (v j) t := by
  classical
  let R := avg w r
  let V := avg w v
  have point : ∃ i, 0 < w i := by
    by_contra! hn
    linarith [sum_nonpos (s:=univ) (fun i _ => hn i)]
  have const_sum (a b : ℝ) : avg w (fun i => a+b*(R-r i))=a := by
    have eq : ∀ i, w i*(a+b*(R-r i))=w i*(a+b*R)-w i*r i*b := by intro i;ring
    unfold avg
    simp_rw [eq]
    rw [sum_sub_distrib,←sum_mul,←sum_mul,h1]
    change 1*(a+b*R)-R*b=a
    ring
  by_cases low : ∃ i, 0 < w i ∧ r i < R
  · obtain ⟨k,hk,kr⟩ := low
    let L := univ.filter (fun i => 0 < w i ∧ r i<R)
    let s := fun i => (v i-V)/(R-r i)
    obtain ⟨a,ha,mx⟩ := L.exists_max_image s ⟨k,mem_filter.mpr ⟨mem_univ _,hk,kr⟩⟩
    have ar := (mem_filter.mp ha).2.2
    have high : ∃ i, 0 < w i ∧ R < r i := by
      by_contra! hn
      have q := sum_lt_sum (s:=univ) (f:=fun i => w i*r i) (g:=fun i => w i*R)
        (fun i _ => by
          rcases (hw i).eq_or_lt with h|h
          · simp only [←h,zero_mul,le_refl]
          exact mul_le_mul_of_nonneg_left (hn i h) h.le)
        ⟨k,mem_univ _,mul_lt_mul_of_pos_left kr hk⟩
      rw [←sum_mul,h1,one_mul] at q
      exact (lt_irrefl R) q
    by_cases same : ∃ i, r i=R ∧ V ≤ v i
    · obtain ⟨i,hi,vi⟩ := same
      exact ⟨i,i,1,by norm_num,by simpa [line] using hi,by simpa [line] using vi⟩
    have good : ∃ j, R < r j ∧ V+s a*(R-r j) ≤ v j := by
      by_contra! hn
      obtain ⟨j,hj,jr⟩ := high
      have h : avg w v < avg w (fun i => V+s a*(R-r i)) := by
        apply sum_lt_sum
        · intro i _
          rcases (hw i).eq_or_lt with h|h
          · simp only [←h,zero_mul,le_refl]
          apply mul_le_mul_of_nonneg_left _ h.le
          rcases lt_trichotomy (r i) R with q|q|q
          · have t := mx i (mem_filter.mpr ⟨mem_univ _,h,q⟩)
            linarith [(div_le_iff₀ (sub_pos.mpr q)).mp t]
          · simp only [q,sub_self,mul_zero,add_zero]
            exact le_of_not_ge fun z => same ⟨i,q,z⟩
          · exact (hn i q).le
        · exact ⟨j,mem_univ _,mul_lt_mul_of_pos_left (hn j jr) hj⟩
      rw [const_sum] at h
      exact (lt_irrefl V) h
    obtain ⟨j,jr,hj⟩ := good
    let t := (r j-R)/(r j-r a)
    have d := sub_pos.mpr (ar.trans jr)
    have t0 : 0 ≤ t := div_nonneg (by linarith) d.le
    have t1 : t ≤ 1 := (div_le_iff₀ d).2 (by linarith)
    have rate : line (r a) (r j) t=R := by unfold line t;field_simp;ring
    refine ⟨a,j,t,⟨t0,t1⟩,rate,?_⟩
    have ea : v a=V+s a*(R-r a) := by unfold s;rw [div_mul_cancel₀ _ (sub_pos.mpr ar).ne'];ring
    change V ≤ line (v a) (v j) t
    unfold line at rate ⊢
    linarith [mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr t1),
      congrArg (fun x : ℝ => t*x) ea,congrArg (fun x : ℝ => s a*x) rate]
  · push Not at low
    have eq : ∀ i, 0 < w i → r i=R := by
      intro i hi
      by_contra ne
      have z := lt_of_le_of_ne (low i hi) (Ne.symm ne)
      have t := sum_lt_sum (s:=univ) (f:=fun j => w j*R) (g:=fun j => w j*r j)
        (fun j _ => by
          rcases (hw j).eq_or_lt with h|h
          · simp only [←h,zero_mul,le_refl]
          exact mul_le_mul_of_nonneg_left (low j h) h.le)
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left z hi⟩
      rw [←sum_mul,h1,one_mul] at t
      exact (lt_irrefl R) t
    have ex : ∃ i, 0 < w i ∧ V ≤ v i := by
      by_contra! hn
      obtain ⟨i,hi⟩ := point
      have t := sum_lt_sum (s:=univ) (f:=fun j => w j*v j) (g:=fun j => w j*V)
        (fun j _ => by
          rcases (hw j).eq_or_lt with h|h
          · simp only [←h,zero_mul,le_refl]
          exact mul_le_mul_of_nonneg_left (hn j h).le h.le)
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hn i hi) hi⟩
      rw [←sum_mul,h1,one_mul] at t
      exact (lt_irrefl V) t
    obtain ⟨i,hi,hv⟩ := ex
    exact ⟨i,i,1,by norm_num,by simpa [line] using eq i hi,by simpa [line] using hv⟩

theorem symmetric_two (P : Law ι) (F : ℝ → ℝ) :
    ∃ i j : ι, ∃ t ∈ Icc (0:ℝ) 1,
      line (1-bits (P.q i)) (1-bits (P.q j)) t=info P ∧
      avg (reflect P).w (fun a => F ((reflect P).q a)) ≤
        line (sym F (P.q i)) (sym F (P.q j)) t := by
  rw [symmetrize]
  have e : info P = avg P.w (fun i => 1-bits (P.q i)) := by
    unfold info avg
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,P.unit]
  rw [e]
  exact two_rates P.w _ _ P.nn P.unit

end InfoAudit
