import Formal.ClockResidentCopies

/-! Add a genuine material record *inside* the joint energy law. Store
one Boolean function of the physical word at each extra bit. Count each
wrong bit separately. Every comparison transports the local errors
unchanged. This is a constraint on the joint state, not a copying
operation on a second system that leaves the first system pure. -/
noncomputable section
namespace ClockNetwork.Resident.Law
open StillGround Finset
variable {D L I : Type} [Fintype I] (A : Law D L) (log : D → Cube I)

def shift (x y : D) (w : Cube I) : Cube I := fun i => w i ^^ (log x i ^^ log y i)

def withLog : Law (D × Cube I) L where
  cost z := A.cost z.1 + (univ.filter fun i => z.2 i ≠ log z.1 i).card
  move p z := (A.move p z.1,shift log z.1 (A.move p z.1) z.2)
  twice p z := by
    simp only [A.twice p _]
    refine Prod.ext rfl ?_
    funext i
    simp only [shift]
    cases z.2 i <;> cases log z.1 i <;> cases log (A.move p z.1) i <;> rfl

theorem log_minimum (x : D) (r : Cube I) :
    (A.withLog log).cost (x,r) = 0 ↔ A.cost x = 0 ∧ r = log x := by
  simp [withLog,filter_eq_empty_iff,funext_iff]

omit [Fintype I] in
theorem shift_ok (x y : D) (r : Cube I) : shift log x y r = log y ↔ r = log x := by
  simp only [funext_iff,shift]
  exact forall_congr' fun i => by cases r i <;> cases log x i <;> cases log y i <;> decide

omit [Fintype I] in
/-- An output bit is physically untouched at any site where the
two local entries agree, even off the legal subspace. -/
theorem no_write (x y : D) (r : Cube I) (i : I) (h : log x i = log y i) :
    shift log x y r i = r i := by simp [shift,h]

def recorded (f : D → ℂ) (z : D × Cube I) := if log z.1 = z.2 then f z.1 else 0

theorem lift (f : D → ℂ) (hf : A.Fit f) :
    (A.withLog log).Fit (recorded log f) := by
  constructor
  · rintro ⟨x,r⟩ h
    by_cases e : log x = r
    · subst r
      simp [recorded,hf.1 x (by simpa [log_minimum] using h)]
    · simp [recorded,e]
  · rintro i ⟨x,r⟩
    simp only [withLog,recorded,hf.2]
    have e : log (A.move i x) = shift log x (A.move i x) r ↔ log x = r :=
      eq_comm.trans ((shift_ok _ _ _ _).trans eq_comm)
    simp only [e]

theorem factor (F : D × Cube I → ℂ) :
    (A.withLog log).Fit F ↔ ∃ f, A.Fit f ∧ F = recorded log f := by
  constructor
  · rintro ⟨u,v⟩
    refine ⟨fun x => F (x,log x),⟨fun x h => u _ (by simpa [log_minimum] using h),?_⟩,?_⟩
    · intro i x
      have t := v i (x,log x)
      simpa only [withLog,(shift_ok log x (A.move i x) (log x)).mpr rfl] using t
    · funext z
      rcases z with ⟨x,r⟩
      by_cases e : log x = r
      · simp [recorded,e]
      · have h := u (x,r) (by simp [log_minimum,Ne.symm e])
        simp [recorded,h,e]
  · rintro ⟨f,h,rfl⟩
    exact lift _ _ _ h

end ClockNetwork.Resident.Law
