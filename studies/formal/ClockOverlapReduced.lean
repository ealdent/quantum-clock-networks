import Formal.ClockOverlapAmplitude

/-! Neither bank reveals the pairing probability even through its
off-diagonal entries. The marginal here is diagonal. We do not claim
to copy an undisturbed pure notebook wave. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident Finset ComplexConjugate Classical MatrixTest
open Resident.Ring (Mask)
variable {V : Type} [Fintype V]

def first (u : Double V) : Op V := fun x y => ∑ z, entry u (x,z) (y,z)
def second (u : Double V) : Op V := fun x y => ∑ z, entry u (z,x) (z,y)

theorem both (u : Double V) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) (x y : V) :
    first (superpose u p) x y + second (superpose u p) x y =
    first u x y + second u x y := by
  simp only [first,second,← sum_add_distrib]
  exact sum_congr rfl fun z _ => congrFun (congrFun (invisible u lo hi) (x,z)) (y,z)

private theorem point (x y : V) (u v : ℂ) :
    (∑ z, conj (if x = z then u else 0) * (if y = z then v else 0)) =
    if x = y then conj u * v else 0 := by
  rw [sum_eq_single x]
  · by_cases k : x = y <;> simp [k,eq_comm]
  · intro z _ ne; simp [Ne.symm ne]
  · simp

omit [Fintype V] in
private theorem symmetric_cross (T : V ≃ V) (k : ∀ x, T (T x) = T.symm (T.symm x)) (x y : V) :
    T x = T.symm y ↔ T.symm x = T y := by
  rw [T.eq_symm_apply,k]
  exact T.symm.eq_symm_apply.symm

/-- The cross terms in the reduced matrix cancel by the order-four
identity. A generic permutation need not have this property. -/
private theorem row (T : V ≃ V) (k : ∀ x, T (T x) = T.symm (T.symm x))
    (f : V → ℂ) (a b : ℂ) (w : a^2+b^2 = 1) (x y : V) :
    let R := fun s z => a * (if T s = z then f s else 0) +
      (Complex.I*b) * (if T.symm s = z then f s else 0)
    (∑ z, (a * conj (if T x = z then f x else 0) -
      (Complex.I*b) * conj (if T.symm x = z then f x else 0)) * R y z) =
    if x = y then conj (f x) * f x else 0 := by
  let S (u v : V) :=
    ∑ z, conj (if u = z then f x else 0) * (if v = z then f y else 0)
  let D := if x = y then conj (f x) * f x else 0
  have r : S (T x) (T y) = D := by
    unfold S D
    rw [point,T.injective.eq_iff]
    split <;> simp_all
  have t : S (T.symm x) (T.symm y) = D := by
    unfold S D
    rw [point,T.symm.injective.eq_iff]
    split <;> simp_all
  have c : S (T x) (T.symm y) = S (T.symm x) (T y) := by
    unfold S
    rw [point,point,symmetric_cross T k]
  dsimp only
  calc
    _ = a^2 * S (T x) (T y) - Complex.I^2*b^2 * S (T.symm x) (T.symm y) +
        a*Complex.I*b * (S (T x) (T.symm y) - S (T.symm x) (T y)) := by
        simp only [S,mul_sum,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
    _ = D := by rw [r,t,c,Complex.I_sq]; linear_combination D * w

variable {n : ℕ} {f : Word n → ℂ}
def reduced (f : Word n → ℂ) := diag (fun x => conj (f x) * f x)

theorem left_bank (k : (device n).Fit f) (i j : Fin n)
    {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    first (superpose (graph f (quarter i j)) p) = reduced f := by
  funext x y
  simp only [first,entry,superpose,Prod.swap_prod_mk,swapped k _ x,swapped k _ y,
    map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,← sub_eq_add_neg]
  exact row (lift (quarter i j)) (fourth i j) f _ _ (roots lo hi) _ _

theorem right_bank (k : (device n).Fit f) (i j : Fin n)
    {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    second (superpose (graph f (quarter i j)) p) = reduced f := by
  funext x y
  have s : superpose (graph f (quarter i j)) 1 = graph f (quarter i j) := by
    funext z; simp [superpose]
  have l := left_bank k i j zero_le_one le_rfl
  rw [s] at l
  have m : second (graph f (quarter i j)) x y = reduced f x y := by
    rw [second]
    simp only [entry,swapped k _ x,swapped k _ y]
    rw [point,(lift (quarter i j)).symm.injective.eq_iff]
    unfold reduced MatrixTest.diag
    split <;> simp_all
  have t := both (graph f (quarter i j)) lo hi x y
  rw [left_bank k i j lo hi,l,m] at t
  exact add_left_cancel t

end ClockNetwork.Overlap.Pair
