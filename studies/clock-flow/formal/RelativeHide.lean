import ClockFlow.RelativePair

/-! Each marginal of a zero-charge state is stationary. In the
minimal pairing, only the correlations retain cross-energy entries. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
  {e : I → ℝ} {f : L → ℝ} {c : I → L}

def data (W : Obs (L × I)) : Obs I := Matrix.of fun i j => ∑ l, W (l,i) (l,j)
def refPart (W : Obs (L × I)) : Obs L := Matrix.of fun l k => ∑ i, W (l,i) (k,i)

omit [DecidableEq I] [DecidableEq L] [Fintype I] in
theorem hide_data {W : Obs (L × I)} (a : Across (matchCharge e f) (matchCharge e f) W) :
    Across e e (data W) := by
  intro i j n
  by_contra b
  apply n
  apply sum_eq_zero
  intro l _
  exact a.entry (show e i-f l ≠ e j-f l from fun h => b (sub_left_inj.mp h))

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem hide_ref {W : Obs (L × I)} (a : Across (matchCharge e f) (matchCharge e f) W) :
    Across f f (refPart W) := by
  intro l k n
  by_contra b
  apply n
  apply sum_eq_zero
  intro i _
  exact a.entry (show e i-f l ≠ e i-f k from fun h => b (sub_right_inj.mp h))

theorem marginal (c : I → L) (A : Obs I) (i j : I) :
    data (onlySide (pair c) A) i j = if c i = c j then A i j else 0 := by
  rw [data,of_apply,sum_eq_single (c i)]
  · simp [pair_entry]
  · intro l _ n
    simp [pair_entry,n]
  simp

omit [Fintype L] in
theorem marginal_r (c : I → L) (A : Obs I) (l k : L) :
    refPart (onlySide (pair c) A) l k =
      if l=k then ∑ i, if l=c i then A i i else 0 else 0 := by
  by_cases a : l=k
  · subst l
    simp [refPart,pair_entry]
  rw [if_neg a,refPart,of_apply]
  apply sum_eq_zero
  intro i _
  rw [pair_entry,if_neg (fun h => a (h.1.trans h.2.symm))]

omit [Fintype L] in
theorem stationary (m : ∀ i, e i = f (c i)) (A : Obs I) :
    Across (matchCharge e f) (matchCharge e f) (onlySide (pair c) A) := by
  intro x y n
  by_cases t : x.1=c x.2 ∧ y.1=c y.2
  · simp [matchCharge,t.1,t.2,m]
  exact False.elim (n (by rw [pair_entry,if_neg t]))

end ClockFlow.RelativeCode
