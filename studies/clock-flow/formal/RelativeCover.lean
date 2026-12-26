import ClockFlow.RelativeHide

/-! If every data label occurs with nonzero probability in even
one supported state, the reference must match every energy. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
  {e : I → ℝ} {f : L → ℝ} {c : I → L}

variable {T : Matrix (L × I) I ℂ}

def covers (T : Matrix (L × I) I ℂ) :=
  ∀ i, ∃ l j, T (l,i) j ≠ 0

omit [DecidableEq I] [DecidableEq L] in
theorem coverage (M : Obs I) (w : ∀ i, data (onlySide T M) i i ≠ 0) : covers T := by
  intro i
  by_contra! z
  apply w i
  simp [data,onlySide,Matrix.mul_apply,z]

theorem needs (z : energy (matchCharge e f) * T = 0) (u : covers T) :
    ∃ c : I → L, ∀ i, e i = f (c i) := by
  choose c j n using u
  refine ⟨c,fun i => ?_⟩
  have a := congrArg (fun V : Matrix (L × I) I ℂ => V (c i,i) (j i)) z
  rw [energy] at a
  simp only [diagonal_mul,zero_apply,mul_eq_zero,Complex.ofReal_eq_zero] at a
  exact sub_eq_zero.mp (a.resolve_right (n i))

omit [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L] in
theorem inject (m : ∀ i, e i = f (c i)) :
    ∃ l : Set.range e → L, Function.Injective l ∧ ∀ a, f (l a) = a.val := by
  let g := Function.surjInv (Set.rangeFactorization_surjective (f:=e))
  have k (a : Set.range e) : f (c (g a)) = a.val := by
    rw [← m]
    exact congrArg Subtype.val (Function.surjInv_eq
      (Set.rangeFactorization_surjective (f:=e)) a)
  refine ⟨fun a => c (g a),?_,k⟩
  intro x y a
  exact Subtype.ext ((k x).symm.trans ((congrArg f a).trans (k y)))

theorem minimum (z : energy (matchCharge e f) * T = 0) (u : covers T) :
    Fintype.card (Set.range e) ≤ Fintype.card L := by
  obtain ⟨_,m⟩ := needs z u
  obtain ⟨l,n,_⟩ := inject m
  exact Fintype.card_le_of_injective l n

omit [DecidableEq I] [DecidableEq L] in
theorem full_levels (m : ∀ i, e i = f (c i))
    (n : Fintype.card (Set.range e) = Fintype.card L) : Function.Injective f := by
  obtain ⟨l,u,t⟩ := inject m
  have a := ((Fintype.bijective_iff_injective_and_card l).mpr ⟨u,n⟩).2
  intro i j
  obtain ⟨x,rfl⟩ := a i
  obtain ⟨y,rfl⟩ := a j
  rw [t,t]
  exact fun h => congrArg l (Subtype.ext h)

omit [Fintype I] [Fintype L] in
theorem pair_covers (c : I → L) : covers (pair c) :=
  fun i => ⟨c i,i,by simp [pair]⟩

end ClockFlow.RelativeCode
