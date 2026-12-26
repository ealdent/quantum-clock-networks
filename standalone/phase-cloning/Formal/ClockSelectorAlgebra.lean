import Formal.ClockSelectorEdges

/-!
Rank-one operators and two-mode projections on an arbitrary
finite cell. Symmetry uses the complex inner product. We will
later put two entire rings into each cell.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y]

open scoped ComplexConjugate
variable (u v w : Y → ℂ) (c : ℂ)

theorem dot_scale_r : dot u (c • v) = c * dot u v := scaled_dot u v c
theorem dot_scale_l : dot (c • u) v = conj c * dot u v := by
  rw [← dual,dot_scale_r,map_mul,dual]

theorem dot_add_r : dot u (v+w) = dot u v + dot u w := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

theorem dot_sub_r : dot u (v-w) = dot u v - dot u w := by
  simp only [dot,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem dot_sub_l : dot (v-w) u = dot v u - dot w u := by
  rw [← dual,dot_sub_r,map_sub,dual,dual]

theorem weight_zero : weight u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_,fun p => by simp [p,weight]⟩
  funext i
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp h i (mem_univ i))

def outer : Operator Y where
  toFun a := dot u a • u
  map_add' a b := by rw [dot_add_r,add_smul]
  map_smul' a b := by rw [dot_scale_r,mul_smul]; rfl

theorem outer_sym : SymmetricOp (outer u) := by
  intro a b
  change dot a (dot u b • u) = dot (dot u a • u) b
  rw [dot_scale_r,dot_scale_l,dual,mul_comm]

theorem outer_apply : outer u v = dot u v • u := rfl

variable (C : Family Bool Y)
def bit (b : Bool) := outer (C.vec b)
def accept : Operator Y := bit C false + bit C true
def difference := outer (C.vec false - C.vec true)

theorem bit_vec (b a : Bool) :
    bit C b (C.vec a) = if a = b then C.vec a else 0 := by
  rw [bit,outer_apply,C.orth]
  by_cases p : a = b
  · simp [p]
  simp [p,Ne.symm p]

theorem accept_vec (a : Bool) : accept C (C.vec a) = C.vec a := by
  cases a <;> simp [accept,bit_vec]

theorem double_accept : accept C (accept C u) = accept C u := by
  rw [show accept C u = dot (C.vec false) u • C.vec false +
    dot (C.vec true) u • C.vec true from rfl,map_add,map_smul,map_smul,accept_vec,accept_vec]

theorem accept_sym : SymmetricOp (accept C) := by
  intro a b
  rw [accept,LinearMap.add_apply,dot_add_r,show dot a (bit C false b) = _
    from outer_sym (C.vec false) _ _, show dot a (bit C true b) = _
    from outer_sym (C.vec true) _ _]
  rw [LinearMap.add_apply,← dual b (_+_),dot_add_r,map_add,dual,dual]
  rfl

theorem difference_vec (a : Bool) : difference C (C.vec a) = C.vec a - C.vec (!a) := by
  rw [difference,outer_apply,dot_sub_l,C.orth,C.orth]
  cases a <;> simp [neg_sub]

end ClockNetwork.Selection
