import SliceTileBlend

/-! # Exact refinement of the one- and two-time interpolants -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
variable {x y : ℝ} {i j : ℤ} {n : ℕ}

theorem blend_integer (i : ℤ) (f : ℤ → ℝ) : blend i f = f i := by
  simp [blend]

theorem blend_mid (i : ℤ) (f : ℤ → ℝ) :
    blend ((i:ℝ)+1/2) f = (f i+f (i+1))/2 := by
  have hi : ⌊(i:ℝ)+1/2⌋ = i := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [blend,hi]
  ring

theorem refine_half (x : ℝ) (f : ℤ → ℝ) :
    blend (x/2) f = blend x (fun i => blend ((i:ℝ)/2) f) := by
  let m := ⌊x/2⌋
  have hm : ⌊x/2⌋ = m := rfl
  have h₁ : (m:ℝ) ≤ x/2 := Int.floor_le _
  have h₂ : x/2 < (m:ℝ)+1 := Int.lt_floor_add_one _
  have ha : ((↑(2*m) : ℝ)/2) = m := by push_cast; ring
  have hb : ((↑(2*m+1) : ℝ)/2) = m+1/2 := by push_cast; ring
  have hc : ((↑(2*m+1+1) : ℝ)/2) = (↑(m+1) : ℝ) := by push_cast; ring
  rw [blend,hm,blend]
  by_cases h : x < 2*(m:ℝ)+1
  · have he : ⌊x⌋ = 2*m := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [he,ha,hb,blend_integer,blend_mid]
    push_cast
    ring
  have he : ⌊x⌋ = 2*m+1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [he,hb,hc,blend_mid,blend_integer]
  push_cast
  ring

def patch (K : ℤ → ℤ → ℝ) (x y : ℝ) := blend x (fun i => blend y (K i))

theorem patch_sum (K : ℤ → ℤ → ℝ) (x y : ℝ) :
    patch K x y = ∑ i ∈ nodes x, ∑ j ∈ nodes y, hat i x * hat j y * K i j := by
  simp only [patch,blend_sum,Finset.mul_sum,mul_assoc]

theorem patch_swap (K : ℤ → ℤ → ℝ) (x y : ℝ) :
    patch K x y = patch (fun j i => K i j) y x := by
  rw [patch_sum,patch_sum,Finset.sum_comm]
  simp only [mul_comm]
def coarse (K : ℤ → ℤ → ℝ) (i j : ℤ) :=
  patch K ((i:ℝ)/2) ((j:ℝ)/2)

theorem patch_refine (K : ℤ → ℤ → ℝ) (x y : ℝ) :
    patch K (x/2) (y/2) = patch (coarse K) x y := by
  rw [patch,refine_half,patch]
  apply congrArg (blend x)
  funext i
  change patch K ((i:ℝ)/2) (y/2) = _
  rw [patch_swap,patch,refine_half]
  apply congrArg (blend y)
  funext j
  exact (patch_swap K ((i:ℝ)/2) ((j:ℝ)/2)).symm

theorem patch_sub (K L : ℤ → ℤ → ℝ) (x y : ℝ) :
    patch K x y - patch L x y = patch (fun i j => K i j - L i j) x y := by
  simp only [patch_sum, mul_sub,Finset.sum_sub_distrib]

#print axioms blend_integer
#print axioms blend_mid
#print axioms refine_half
#print axioms patch_sum
#print axioms patch_swap
#print axioms patch_refine
#print axioms patch_sub

end Mesh

end ADM.Slice
