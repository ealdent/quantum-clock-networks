import ModularTime.AreaLawSeries

/-! Projection onto q consecutive frequencies and the exact success of an interval
answer. Negative starting points and truncated intervals are included. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m q : ℕ}

def atIndex (v : Fin m → E) (k : ℤ) :=
  if h : 0 ≤ k ∧ k < (m:ℤ) then v ⟨k.toNat,by omega⟩ else 0

def kept (q : ℕ) (y : ℤ) (v : Fin m → E) (i : Fin q) :=
  atIndex v (y+i.val)

omit [InnerProductSpace ℂ E] in
theorem extract {F : Type*} [AddCommMonoid F] (v : Fin m → E)
    (f : E → F) (hf : f 0=0) (k : ℤ) :
    (∑ j, if k = (j.val:ℤ) then f (v j) else 0) = f (atIndex v k) := by
  unfold atIndex
  split_ifs with h
  · rw [sum_eq_single_of_mem (⟨k.toNat,by omega⟩ : Fin m) (mem_univ _),if_pos (by
      dsimp only; omega)]
    intro j _ hj
    exact if_neg (by intro hh; exact hj (Fin.ext (by dsimp only; omega)))
  rw [hf]
  exact sum_eq_zero fun j _ => if_neg (by omega)

theorem projected (p : Fin q → E) (y : ℤ) (v : Fin m → E) :
    (∫ t, ⟪series 0 p t,series y v t⟫_ℂ ∂circle) =
      ∑ i, ⟪p i,kept q y v i⟫_ℂ := by
  rw [matched]
  exact sum_congr rfl fun i _ =>
    extract v (fun z => ⟪p i,z⟫_ℂ) (inner_zero_right _) _

def accepted (q : ℕ) (y : ℤ) (v : Fin m → E) :=
  ∑ j : Fin m, if y ≤ (j.val:ℤ) ∧ (j.val:ℤ) < y+q then ‖v j‖^2 else 0

omit [InnerProductSpace ℂ E] in
theorem kept_sum (v : Fin m → E) (q : ℕ) (y : ℤ) :
    (∑ i, ‖kept q y v i‖^2) = accepted q y v := by
  have h (k : ℤ) := extract v (fun z => ‖z‖^2) (by simp) k
  simp only [kept,← h]
  rw [sum_comm,accepted]
  apply sum_congr rfl
  intro j _
  by_cases hj : y ≤ (j.val:ℤ) ∧ (j.val:ℤ) < y+q
  · rw [if_pos hj,sum_eq_single_of_mem
      (⟨((j.val:ℤ)-y).toNat,by omega⟩ : Fin q) (mem_univ _),if_pos (by dsimp only; omega)]
    intro i _ hi
    exact if_neg (by intro hh; exact hi (Fin.ext (by dsimp only; omega)))
  rw [if_neg hj]
  exact sum_eq_zero fun i _ => if_neg (by omega)

theorem kept_norm (v : Fin m → E) (q : ℕ) (y : ℤ) :
    (∫ t, ‖series 0 (kept q y v) t‖^2 ∂circle) = accepted q y v :=
  (parseval _).trans (kept_sum _ _ _)

theorem kept_inner (v : Fin m → E) (q : ℕ) (y : ℤ) :
    (∫ t, ⟪series 0 (kept q y v) t,series y v t⟫_ℂ ∂circle) =
      (accepted q y v : ℂ) := by
  rw [projected,← kept_sum,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => square_self _

end ModularTime.Gowdy.HistoryReader.Angles
