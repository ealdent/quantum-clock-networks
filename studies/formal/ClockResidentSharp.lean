import Formal.ClockResidentExtensions

/-! Explicit states attaining the bounds with a nonzero rejection
rate. These alternatives only have to satisfy the stated calibration
checks. Their local density matrices need not be the ideal one. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Cell
open Finset StillGround

def unverified (x y : ℝ) : Pages Bool where
  dark r := if r then 0 else ↑(2*q)
  off r := if r then y else ↑(q*(1-x))
  lit r := if r then -↑y else ↑(q*(1-x))

theorem noise_values (x y : ℝ) (h : y^2 + (1-x)^2/2 = 1) :
    let P := unverified x y
    balanced P ∧ 6 * reject P = x^2 ∧ guess P id = 1-(1-x)^2/4 := by
  have s : q^2 = 1/2 := (sq q).trans q_sq
  dsimp only
  simp [balanced,unverified,guess,rightAt,reject,Law.mass,residual,Complex.normSq_apply]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · linarith
  · linear_combination 2*h + 2*(1-x)^2*s
  · linear_combination 2*x^2*s
  · linarith

theorem noise_sharp {n : ℕ} (a : Mask n) (i : Fin n) (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    ∃ (P : Pages Bool) (B : Bool → Mask n), balanced P ∧ 6 * reject P = x^2 ∧
      adjacentWeight P a i B = 1 - (1-x)^2/4 := by
  let y := Real.sqrt (1-(1-x)^2/2)
  have k : y^2 + (1-x)^2/2 = 1 := by
    rw [show y^2 = 1-(1-x)^2/2 from Real.sq_sqrt (by nlinarith)]
    ring
  obtain ⟨h,t,u⟩ := noise_values x y k
  exact ⟨unverified x y,fun r => if id r then a else StillGround.flip i a,h,t,
    (opposite (unverified x y) a i id).trans u⟩

def marked (x y : ℝ) : Pages (Bool × Bool) where
  dark r := if r.2 then y else x
  off r := if r.1 then 0 else if r.2 then x else y
  lit r := if r.1 then if r.2 then x else y else 0

theorem reliable_values (x y : ℝ) (h : x^2+y^2 = 1) :
    let P := marked x y
    balanced P ∧ accuracy P Prod.fst = 1 ∧
    guess P Prod.snd = x^2 ∧ 3 * reject P = (x-y)^2 := by
  dsimp only
  simp [balanced,marked,accuracy,hit,guess,rightAt,reject,residual,Law.mass,
    Fintype.sum_prod_type,Complex.normSq_apply]
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith

theorem reliable_sharp (x y : ℝ) (h : x^2+y^2 = 1) :
    let P := marked x y
    (2*guess P Prod.snd-1)^2 + (1-3*reject P)^2 = 1 := by
  obtain ⟨_,_,a,b⟩ := reliable_values x y h
  dsimp only
  rw [a,b,show 1-(x-y)^2 = 2*x*y by linarith]
  linear_combination 4*x^2*h

end ClockNetwork.Resident.Ring.Cell
