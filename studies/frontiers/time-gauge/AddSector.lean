import Frontiers.time_gauge.extensions.Coherences

/-! Add a second, disjoint, rank-one measurement to an optimal test.
Coarse-graining the two yes outcomes still gives a single binary test. -/
namespace SizeTest
open Complex Matrix SizeRead
open scoped ComplexOrder
noncomputable section

def ray (w : Joint) : Test := vecMulVec w (star w)
def confined (w : Joint) (n : ℕ) := ∀ i, sector i ≠ n → w i = 0

theorem ray_square {v : Joint} (u : star v ⬝ᵥ v = 1) :
    (ray v)ᴴ = ray v ∧ ray v * ray v = ray v := by
  simp [ray,conjTranspose_vecMulVec,vecMulVec_mul_vecMulVec,u]

theorem ray_block {v : Joint} {n : ℕ} (h : confined v n) : block (ray v) := by
  intro i j e
  by_cases a : sector i = n
  · have c : sector j ≠ n := fun q => e (a.trans q.symm)
    simp [ray,vecMulVec_apply,h j c]
  simp [ray,vecMulVec_apply,h i a]

theorem apart_blocks {v w : Joint} {m n : ℕ} (x : confined v n) (y : confined w m)
    (d : n ≠ m) : ray v * ray w = 0 := by
  have e : star v ⬝ᵥ w = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : sector i = n
    · simp [y i (h ▸ d : sector i ≠ m)]
    simp [x i h]
  rw [ray,ray,vecMulVec_mul_vecMulVec,e,zero_smul]
  ext i j
  simp

theorem augment {v w : Joint} {n : ℕ}
    (u : star v ⬝ᵥ v = 1) (b : star w ⬝ᵥ w = 1)
    (x : confined v 2) (y : confined w n) (d : 2 ≠ n) :
    Allowed (ray v + ray w) ∧ gain (ray v + ray w) = gain (ray v) := by
  obtain ⟨r,a⟩ := ray_square u
  obtain ⟨s,c⟩ := ray_square b
  have p : (ray v + ray w)ᴴ = ray v + ray w := by rw [conjTranspose_add,r,s]
  have q : (ray v + ray w)*(ray v + ray w) = ray v + ray w := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,a,apart_blocks x y d,
      apart_blocks y x d.symm,c,add_zero,zero_add]
  refine ⟨⟨(posSemidef_vecMulVec_self_star v).add (posSemidef_vecMulVec_self_star w),?_,?_⟩,?_⟩
  · have t := posSemidef_conjTranspose_mul_self (1-(ray v+ray w))
    rw [conjTranspose_sub,conjTranspose_one,p,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,q,sub_self,sub_zero] at t
    exact t
  · intro i j e
    rw [add_apply,ray_block x i j e,ray_block y i j e,add_zero]
  · simp [gain,ray,vecMulVec_apply,y mid d]

def wing (j : Fin 3) (z : ℂ) : Joint :=
  ((Real.sqrt 2:ℂ)/2) • (Pi.single (side j) 1 + Pi.single (side j).swap z)

theorem unit_wing {j : Fin 3} (d : j ≠ 1) {z : ℂ} (n : ‖z‖ = 1) :
    star (wing j z) ⬝ᵥ wing j z = 1 := by
  have a : side j ≠ (side j).swap := fun h => d (congrArg Prod.snd h)
  have r : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [wing,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,star_add,star_single,
    add_dotProduct,single_dotProduct,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne a,
    Pi.single_eq_of_ne a.symm,star_one,one_mul,add_zero,zero_add,star_def,conj_mul',n,
    map_div₀,conj_ofReal,map_ofNat,ofReal_one]
  linear_combination r / 2

theorem wing_sector (j : Fin 3) (z : ℂ) : confined (wing j z) (1+j.val) := by
  intro i d
  have e : i ≠ side j := fun p => d (by rw [p];rfl)
  have f : i ≠ (side j).swap := fun p => d (by rw [p];exact Nat.add_comm _ _)
  simp [wing,e,f]

def double (j : Fin 3) (v z : ℂ) := sharpTest v + ray (wing j z)

theorem full {j : Fin 3} (d : j ≠ 1) {v z : ℂ} (m : ‖v‖ = 1) (n : ‖z‖ = 1) :
    Allowed (double j v z) ∧ ‖gain (double j v z)‖ = Real.sqrt 2/2 := by
  obtain ⟨u,g⟩ := augment (unit_beam m) (unit_wing d n) (beam_sector v) (wing_sector j z)
    (by omega)
  exact ⟨u,(congrArg norm g).trans (optimal m).2.1⟩

end
end SizeTest
