import ClockFlow.RelativeSpace

/-! If preserving the data labels is dropped, only the largest
degeneracy matters when the reference levels may be chosen freely. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
  {e : I → ℝ} {f : L → ℝ} {c : I → L}

def multiplicity (e : I → ℝ) (r : ℝ) := Fintype.card {i : I // e i=r}

omit [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L] in
def regroup (e : I → ℝ) (f : L → ℝ) :
    Cells (matchCharge e f) ≃ Σ l : L, {i : I // e i=f l} where
  toFun x := ⟨x.val.1, x.val.2, sub_eq_zero.mp x.property⟩
  invFun x := ⟨(x.1,x.2.val),sub_eq_zero.mpr x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] [DecidableEq L] in
theorem counted (e : I → ℝ) (f : L → ℝ) :
    Fintype.card (Cells (matchCharge e f)) = ∑ l, multiplicity e (f l) := by
  rw [Fintype.card_congr (regroup e f),Fintype.card_sigma]
  rfl

omit [DecidableEq I] in
theorem largest [Nonempty I] (e : I → ℝ) :
    ∃ r : ℝ, ∀ t, multiplicity e t ≤ multiplicity e r := by
  obtain ⟨i,_,k⟩ := exists_max_image univ (fun i => multiplicity e (e i)) univ_nonempty
  refine ⟨e i,fun t => ?_⟩
  by_cases b : ∃ j, e j=t
  · obtain ⟨j,rfl⟩ := b
    exact k j (mem_univ _)
  have z : IsEmpty {j : I // e j=t} := ⟨fun x => b ⟨x.val,x.property⟩⟩
  rw [multiplicity,Fintype.card_eq_zero]
  exact Nat.zero_le _

theorem free_storage (L : Type*) [Fintype L] [DecidableEq L] {r : ℝ}
    (k : ∀ t, multiplicity e t ≤ multiplicity e r) :
    (∃ (f : L → ℝ) (T : Matrix (L × I) I ℂ), Tᴴ*T=1 ∧ energy (matchCharge e f)*T=0) ↔
    Fintype.card I ≤ Fintype.card L * multiplicity e r := by
  simp only [capacity,counted]
  constructor
  · rintro ⟨f,a⟩
    apply a.trans
    simpa using sum_le_sum (s:=univ) (fun l _ => k (f l))
  exact fun a => ⟨fun _ => r,by simpa using a⟩

end ClockFlow.RelativeCode
