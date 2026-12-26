import ClockFlow.SectorApparatus

/-! A blank two-dimensional apparatus realizes equality in the
two-sector error bound at every real mixing angle. -/
noncomputable section
namespace ClockFlow.Cells.Example
open Matrix Finset
abbrev Four := Bool × Bool

def cost : Local Four := diagonal fun i => if i.2 then 1/2 else 0
def occupied (i : Four) := !i.1

def mix (a b : ℝ) : Local Four := Matrix.of fun j i =>
  if i.1=i.2 then
    if j=i then (a:ℂ) else if j=(!i.1,!i.2) then if i.1 then -b else b else 0
  else if j=i then 1 else 0

def src : Four := (false,false)
def dst : Four := (true,true)

def basis (i : Four) (j : Four) : ℂ := if i=j then 1 else 0

theorem mix_unitary (a b : ℝ) (h : a^2+b^2=1) : Reversible (mix a b) := by
  have w : (a:ℂ)*a+b*b=1 := by exact_mod_cast (by nlinarith : a*a+b*b=1)
  constructor <;> apply Matrix.ext <;> rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;>
    simp [mix,mul_apply,Fintype.sum_prod_type] <;> first | ring1 | linear_combination w

theorem stays (a b : ℝ) :
    mix a b *ᵥ basis (true,false) = basis (true,false) := by
  funext i
  rcases i with ⟨_|_,_|_⟩ <;> simp [basis,mulVec,dotProduct,mul_ite,mix]

theorem mark_src : mark occupied *ᵥ basis src = basis src := by
  funext j
  rcases j with ⟨_|_,_|_⟩ <;> simp [basis,mark,occupied,src,mulVec_diagonal]

theorem success (a b : ℝ) :
    leaves occupied (mix a b *ᵥ basis src) = b^2 := by
  simp [leaves,Fintype.sum_prod_type,basis,mulVec,dotProduct,mix,occupied,src,
    mul_ite,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem error0 (a b : ℝ) :
    sizeSq (defect (mix a b) cost *ᵥ basis src) = b^2/4 := by
  have h (i : Four) : (defect (mix a b) cost *ᵥ basis src) i =
      if i=dst then -(b:ℂ)/2 else 0 := by
    rcases i with ⟨_|_,_|_⟩ <;>
      simp [defect,mulVec,dotProduct,basis,mul_ite,cost,mul_diagonal,diagonal_mul,
        mix,src,dst]
    ring
  simp [sizeSq,h,Fintype.sum_prod_type,dst]
  ring_nf
  rw [sq_abs]

theorem error1 (a b : ℝ) :
    sizeSq (defect (mix a b) (cost+mark occupied) *ᵥ basis src) = b^2/4 := by
  have h (i : Four) : (defect (mix a b) (cost+mark occupied) *ᵥ basis src) i =
      if i=dst then (b:ℂ)/2 else 0 := by
    rcases i with ⟨_|_,_|_⟩ <;>
      simp [defect,mulVec,dotProduct,basis,mul_ite,cost,mul_diagonal,diagonal_mul,
        mix,src,dst,mark,occupied]
    ring
  simp [sizeSq,h,Fintype.sum_prod_type,dst]
  ring_nf
  rw [sq_abs]

end ClockFlow.Cells.Example
