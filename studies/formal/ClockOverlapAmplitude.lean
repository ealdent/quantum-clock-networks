import Formal.ClockOverlapCoherence

/-! Instantiate the coherent pair using only the two compatible
orientations of a local square. Every nonzero amplitude corresponds
to one admitted comparison. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident Classical
open Resident.Ring (Mask)
variable {n : ℕ} {i j : Fin n} {f : Word n → ℂ}

def graph (f : Word n → ℂ) (e : Mask n ≃ Mask n) : Double (Word n) := fun z =>
  if lift e z.1 = z.2 then f z.1 else 0

theorem swapped (k : (device n).Fit f) (e : Mask n ≃ Mask n) (x y : Word n) :
    graph f e (y,x) = if (lift e).symm x = y then f x else 0 := by
  simp only [graph,Equiv.symm_apply_eq]
  by_cases t : lift e y = x
  · subst x
    simp [show f (lift e y) = f y from congrFun (fixed_wave e k) y]
  · rw [if_neg t,if_neg (Ne.symm t)]

theorem fourth (i j : Fin n) (x : Word n) :
    lift (quarter i j) (lift (quarter i j) x) =
    (lift (quarter i j)).symm ((lift (quarter i j)).symm x) := by
  simp only [lift,quarter,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,Word.mk.injEq,and_true]
  funext a
  simp [Bool.xor_left_comm]

theorem separate (ne : i ≠ j) (x : Word n) :
    lift (quarter i j) x ≠ (lift (quarter i j)).symm x := by
  intro eq
  have t := congrArg (fun y : Word n => y.flags i) eq
  simp [lift,quarter,ne] at t

theorem born (k : (device n).Fit f) (ne : i ≠ j)
    {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) (x y : Word n) :
    Complex.normSq (superpose (graph f (quarter i j)) p (x,y)) =
      pairs f (quarter i j) p x y := by
  rw [superpose,Prod.swap_prod_mk,swapped k _ x y]
  let T := lift (quarter i j)
  have a : T x ≠ T.symm x := separate ne x
  change Complex.normSq (_ * (if T x = y then f x else 0) +
    _ * (if T.symm x = y then f x else 0)) =
    (if T x = y then _ else 0) + (if T.symm x = y then _ else 0)
  have b : 0 ≤ 1-p := sub_nonneg.mpr hi
  by_cases u : T x = y
  · subst y
    simp [Ne.symm a,Complex.normSq_ofReal,← sq,Real.sq_sqrt lo,weight]
  by_cases v : T.symm x = y
  · simp [u,v,Complex.normSq_ofReal,← sq,Real.sq_sqrt b,weight]
  · simp [u,v]

theorem joint_law (k : (device n).Fit f) {x : Word n} (l : x.flags i = true)
    (d : x.flags j = false) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    let u := superpose (graph f (quarter i j)) p
    let K := fun x y => Complex.normSq (u (x,y))
    Possible f K ∧ acquired K x i = p * weight f x := by
  have ne : i ≠ j := by rintro rfl; simp [l] at d
  have t := continuum l d k p lo hi
  dsimp only
  simp_rw [born k ne lo hi]
  exact ⟨t.1,t.2.2⟩

end ClockNetwork.Overlap.Pair
