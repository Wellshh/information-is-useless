import InfoAudit.StationarySplit
noncomputable section
namespace InfoAudit.Search
open Finset
set_option maxHeartbeats 1800000

open Set
abbrev Box := ℝ × ℝ
def contains (I : Box) (x : ℝ) := x ∈ Icc I.1 I.2
def bisect (f : ℝ → ℝ) : ℕ → ℝ → ℝ → Box
  | 0,a,b => (a,b)
  | n+1,a,b => if f ((a+b)/2) ≤ 0 then bisect f n ((a+b)/2) b
                else bisect f n a ((a+b)/2)

theorem shrink (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    (bisect f n a b).2-(bisect f n a b).1=(b-a)/2^n := by
  induction n generalizing a b with
  | zero => simp [bisect]
  | succ n ih =>
    rw [bisect];split <;> rw [ih,pow_succ] <;> ring

theorem keep {f : ℝ → ℝ} (n : ℕ) {a b r : ℝ} (h : StrictMonoOn f (Icc a b))
    (hr : r ∈ Icc a b) (e : f r=0) : contains (bisect f n a b) r := by
  induction n generalizing a b with
  | zero => exact hr
  | succ n ih =>
    have m : (a+b)/2 ∈ Icc a b := ⟨by linarith [hr.1,hr.2],by linarith [hr.1,hr.2]⟩
    rw [bisect]
    split
    · next z =>
      apply ih (h.mono (Icc_subset_Icc m.1 le_rfl))
      exact ⟨le_of_not_gt fun lt => by linarith [h hr m lt],hr.2⟩
    · next z =>
      apply ih (h.mono (Icc_subset_Icc le_rfl m.2))
      exact ⟨hr.1,le_of_not_gt fun lt => by linarith [h m hr lt]⟩

def scan (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : List Box :=
  if f a ≤ 0 ∧ 0 ≤ f b then [bisect f n a b] else []

def Covers (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (out : List Box) :=
  (∀ r ∈ Icc a b, f r=0 → ∃ I ∈ out, contains I r) ∧
  (∀ I ∈ out, I.2-I.1 ≤ (b-a)/2^n ∧ ∃ r ∈ Icc a b, f r=0 ∧ contains I r)

theorem scan_spec {f : ℝ → ℝ} (n : ℕ) {a b : ℝ} (ab : a ≤ b)
    (cf : Continuous f) (mono : StrictMonoOn f (Icc a b)) :
    Covers f a b n (scan f n a b) := by
  constructor
  · intro r h e
    have x := mono.monotoneOn (left_mem_Icc.mpr ab) h h.1
    have y := mono.monotoneOn h (right_mem_Icc.mpr ab) h.2
    exact ⟨_,by simp [scan,show f a ≤ 0 by linarith,show 0 ≤ f b by linarith],keep n mono h e⟩
  · intro I h
    unfold scan at h
    split at h
    · next z =>
      obtain ⟨r,hr,e⟩ := intermediate_value_Icc ab cf.continuousOn
        (show (0:ℝ) ∈ Icc (f a) (f b) from z)
      have he := List.mem_singleton.mp h
      rw [he]
      exact ⟨(shrink f n a b).le,r,hr,e,keep n mono hr e⟩
    · simp at h

def isolate (C m b a z : ℝ) (n : ℕ) :=
  scan (diff C b m) n a (cut C m a z) ++
  scan (fun x => -diff C b m x) n (cut C m a z) z

theorem isolate_spec (C m b a z : ℝ) (n : ℕ) (cp : 0 < C) (a0 : 0 ≤ a)
    (az : a ≤ z) (z1 : z ≤ 1/2) :
    Covers (diff C b m) a z n (isolate C m b a z n) := by
  have cf : Continuous (diff C b m) := by unfold diff bits;fun_prop
  obtain ⟨t,h,k⟩ := split C m b a z cp a0 az z1
  have l := scan_spec n t.1 cf h
  have r := scan_spec n t.2 cf.neg (fun _ hx _ hy e => neg_lt_neg (k hx hy e))
  constructor
  · intro p hp e
    rcases le_total p (cut C m a z) with u|u
    · obtain ⟨I,hi,sub⟩ := l.1 p ⟨hp.1,u⟩ e
      exact ⟨I,List.mem_append.mpr (.inl hi),sub⟩
    · obtain ⟨I,hi,sub⟩ := r.1 p ⟨u,hp.2⟩ (neg_eq_zero.mpr e)
      exact ⟨I,List.mem_append.mpr (.inr hi),sub⟩
  · intro I hi
    rcases List.mem_append.mp hi with u|u
    · obtain ⟨le,p,hp,e,sub⟩ := l.2 I u
      exact ⟨le.trans (div_le_div_of_nonneg_right (by linarith [t.2]) (by positivity)),
        p,⟨hp.1,hp.2.trans t.2⟩,e,sub⟩
    · obtain ⟨le,p,hp,e,sub⟩ := r.2 I u
      exact ⟨le.trans (div_le_div_of_nonneg_right (by linarith [t.1]) (by positivity)),
        p,⟨t.1.trans hp.1,hp.2⟩,neg_eq_zero.mp e,sub⟩

structure Piece where
  a : ℝ
  z : ℝ
  b : ℝ
  m : ℝ
def scanAll (C : ℝ) (L : List Piece) (n : ℕ) :=
  L.flatMap fun i => isolate C i.m i.b i.a i.z n

theorem exhaustive (f : ℝ → ℝ) (C : ℝ) (L : List Piece) (n : ℕ) (cp : 0<C)
    (range : ∀ i ∈ L, 0 ≤ i.a ∧ i.a ≤ i.z ∧ i.z ≤ 1/2)
    (cover : ∀ x ∈ Icc (0:ℝ) (1/2), ∃ i ∈ L, x ∈ Icc i.a i.z)
    (piece : ∀ i ∈ L, ∀ x ∈ Icc i.a i.z, f x=diff C i.b i.m x) :
    Covers f 0 (1/2) n (scanAll C L n) := by
  constructor
  · intro p h e
    obtain ⟨i,hi,hp⟩ := cover p h
    obtain ⟨a,b,c⟩ := range i hi
    obtain ⟨I,hI,v⟩ := (isolate_spec C i.m i.b i.a i.z n cp a b c).1 p hp
      ((piece i hi p hp).symm.trans e)
    exact ⟨I,List.mem_flatMap.mpr ⟨i,hi,hI⟩,v⟩
  · intro I h
    obtain ⟨i,hi,hI⟩ := List.mem_flatMap.mp h
    obtain ⟨a,b,c⟩ := range i hi
    obtain ⟨le,p,hp,e,v⟩ := (isolate_spec C i.m i.b i.a i.z n cp a b c).2 I hI
    exact ⟨le.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)),
      p,⟨a.trans hp.1,hp.2.trans c⟩,(piece i hi p hp).trans e,v⟩
end InfoAudit.Search
