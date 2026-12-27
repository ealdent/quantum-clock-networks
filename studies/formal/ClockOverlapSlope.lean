import Formal.ClockOverlapSeam

/-! Certify a single failed bond using ordinary bonds and a binary pad.
No failure count or comparison of total energies enters the local test. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident.Ring (Mask Good bad back faults stripe)
open Finset
variable {n : ℕ} [NeZero n] {a : Mask n} {b : Bool}

/-- Away from the seam a run of b may end, but cannot resume. -/
def Fits (a : Mask n) (b : Bool) :=
  ∀ i : Fin n, 0 < i.val → a i = b → a (back i) = b

omit [NeZero n] in
theorem earlier (h : Fits a b) (i j : Fin n) (lt : i ≤ j) (k : a j = b) : a i = b := by
  have aux : ∀ m (u : m < n), i.val ≤ m → a ⟨m,u⟩ = b → a i = b := by
    intro m
    induction m with
    | zero =>
      intro u l q
      exact (congrArg a (Fin.ext (show i.val = 0 by omega))).trans q
    | succ m ih =>
      intro u l q
      by_cases e : i.val = m+1
      · exact (congrArg a (Fin.ext e)).trans q
      apply ih (by omega) (by omega)
      simpa [back] using h ⟨m+1,u⟩ (by simp) q
  exact aux j.val j.isLt lt k

theorem legal (h : Fits a b) : Good a := by
  let s := univ.filter fun i => a i ≠ b
  by_cases t : s.Nonempty
  · let k := s.min' t
    have eq : a = stripe b k.val := by
      funext i
      rw [stripe]
      split
      · next l =>
        by_contra q
        exact not_le_of_gt l (show k ≤ i from s.min'_le _ (mem_filter.mpr ⟨mem_univ i,q⟩))
      · next l =>
        have d := (mem_filter.mp (s.min'_mem t)).2
        have e : a i ≠ b := fun q => d (earlier h k i (le_of_not_gt l) q)
        cases b <;> cases g : a i <;> simp_all
    rw [Good,eq,Resident.Ring.sole b k,card_singleton]
  · have eq : a = stripe (!b) 0 := by
      funext i
      have c : a i = b := by
        by_contra q
        exact t ⟨i,mem_filter.mpr ⟨mem_univ i,q⟩⟩
      simp [stripe,c]
    rw [Good,eq]
    exact card_eq_one.mpr ⟨0,Resident.Ring.sole (!b) 0⟩

omit [NeZero n] in
theorem stripe_fits (b : Bool) (k : ℕ) : Fits (stripe b k : Mask n) b := by
  intro i l e
  cases b <;> simp [stripe,back,l.ne'] at e ⊢ <;> omega

theorem ends (t : Good a) : Fits a b ↔ (a 0 ≠ a (back 0) → a 0 = b) := by
  constructor
  · intro h ne
    by_contra d
    have e : a (back 0) = b := by
      revert ne d
      cases a 0 <;> cases a (back 0) <;> cases b <;> decide
    exact d (earlier h _ _ (Fin.zero_le _) e)
  intro h
  obtain ⟨k,u⟩ := card_eq_one.mp (show (faults a).card = 1 from t)
  obtain ⟨c,rfl⟩ := Resident.Ring.shape u
  by_cases z : k.val = 0
  · simp [Fits,stripe,z]
  · have same : c = b := by
      have q : (back (0 : Fin n)).val ≥ k.val := by simp [back]; omega
      simpa [stripe,Nat.pos_of_ne_zero z,not_lt.mpr q] using h
    exact same ▸ stripe_fits c k.val

end ClockNetwork.Overlap.Pad
