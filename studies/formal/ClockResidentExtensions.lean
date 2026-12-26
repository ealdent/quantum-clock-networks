import Formal.ClockResidentAdjacent
import Formal.ClockResidentLocalCheck

/-! Sharpness even with the entire local density matrix fixed. An
isometric encoding of the lamp in two jointly readable bits can trade
the reliability of the lamp for evidence of which report is present. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Cell
open Finset StillGround
variable (x y : ℝ)

/-- The first register predicts the lamp. The second predicts the flag.
The normalization is 2(x²+y²)=1. -/
def encode : (Bool → ℂ) →ₗ[ℂ] ((Bool × Bool) → ℂ) where
  toFun v r := v false * (if r.1 then (y:ℂ) else x) +
    v true * sign r.2 * (if r.1 then (x:ℂ) else y)
  map_add' v w := by funext r; cases e : r.1 <;> simp [e] <;> ring
  map_smul' c v := by funext r; cases e : r.1 <;> simp [e] <;> ring

theorem preserves (h : 2*(x^2 + y^2) = 1) (v : Bool → ℂ) :
    Law.mass (encode x y v) = Law.mass v := by
  simp [Law.mass,encode,Fintype.sum_prod_type,sign,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  linear_combination ((v true).re^2+(v true).im^2+(v false).re^2+(v false).im^2) * h

def extension := applyOutside lamp (encode x y)

theorem exact_local (h : 2*(x^2 + y^2) = 1) : Ideal (extension x y) :=
  outside lamp (encode x y) (preserves x y h) prototype

theorem reads (h : 2*(x^2 + y^2) = 1) :
    accuracy (extension x y) Prod.fst = 2*x^2 ∧
    guess (extension x y) Prod.snd = 1/2 + x*y := by
  constructor <;>
    simp [accuracy,guess,hit,rightAt,extension,applyOutside,lamp,encode,Fintype.sum_prod_type,
      sign,Complex.normSq_apply]
  · ring
  · linarith

theorem tight (h : 2*(x^2 + y^2) = 1) :
    (4*guess (extension x y) Prod.snd - 2)^2 +
      (2*accuracy (extension x y) Prod.fst - 1)^2 = 1 := by
  rw [(reads x y h).1,(reads x y h).2]
  linear_combination 8*x^2 * h

theorem attainable (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ P : Pages (Bool × Bool), Ideal P ∧ accuracy P Prod.fst = p ∧
      guess P Prod.snd = (1 + Real.sqrt (p*(1-p)))/2 := by
  let a := Real.sqrt (p/2)
  let b := Real.sqrt ((1-p)/2)
  have v : a^2 = p/2 := Real.sq_sqrt (by positivity)
  have u : b^2 = (1-p)/2 := Real.sq_sqrt (by linarith)
  have h : 2*(a^2+b^2) = 1 := by linarith
  refine ⟨extension a b,exact_local a b h,?_,?_⟩
  · rw [(reads a b h).1,v]; ring
  · have e : Real.sqrt (p*(1-p)) = 2*(a*b) := by
      have w : p*(1-p) = (2*(a*b))^2 := by rw [mul_pow,mul_pow,v,u]; ring
      rw [w,Real.sqrt_sq (by unfold a b; positivity)]
    rw [(reads a b h).2,e]
    ring

theorem best (a : Mask n) (i : Fin n) :
    ∃ (P : Pages (Bool × Bool)) (B : Bool × Bool → Mask n),
      Ideal P ∧ adjacentWeight P a i B = 3/4 := by
  have h : 2*((1/2:ℝ)^2+(1/2:ℝ)^2) = 1 := by norm_num
  refine ⟨extension (1/2) (1/2),fun r => if r.2 then a else StillGround.flip i a,
    exact_local _ _ h,?_⟩
  rw [opposite _ _ _ Prod.snd,(reads _ _ h).2]
  norm_num

end ClockNetwork.Resident.Ring.Cell
