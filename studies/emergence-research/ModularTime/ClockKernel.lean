import ModularTime.Mobius

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def directions (g : H) (k : ℂ → H) := insert g (k '' {w | ‖w‖ < 1})

/-- Normalized atom and the kernel of the continuous part in disc coordinates. -/
structure Frame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  g : H
  k : ℂ → H
  ground : ⟪g,g⟫_ℂ = 1
  normal : ∀ z, ⟪g,k z⟫_ℂ = 0
  gram : ∀ v w, ‖v‖ < 1 → ‖w‖ < 1 → ⟪k v,k w⟫_ℂ = 1/(1-conj v*w)
  total : Dense ((Submodule.span ℂ (directions g k)) : Set H)

namespace Frame
variable (C : Frame H) {z w v : ℂ}

theorem normal' (z : ℂ) : ⟪C.k z,C.g⟫_ℂ = 0 := by
  rw [← inner_conj_symm,C.normal,map_zero]

def graph (z : ℂ) : Set (H × H) :=
  insert (C.g,0) ((fun w => (C.k w,pivot z w • C.k w)) '' {w | ‖w‖ < 1})

theorem domain_all (z : ℂ) : Prod.fst '' C.graph z = directions C.g C.k := by
  rw [graph,directions,Set.image_insert_eq,Set.image_image]

theorem spend (a : z ∈ disc) (b : ‖v‖ < 1) (c : ‖w‖ < 1) :
    account C.g (C.k z) (gap z) (C.k v,pivot z v • C.k v) (C.k w,pivot z w • C.k w) := by
  simp only [account,inner_smul_left,inner_smul_right,C.normal',C.normal,mul_zero,add_zero]
  rcases (member.mp a).eq_or_lt with d|d
  · rw [edge d b,edge d c,gap_zero d]
    have e : conj z*z = 1 := by rw [Complex.conj_mul',d];simp
    rw [map_neg]
    push_cast
    linear_combination ⟪C.k v,C.k w⟫_ℂ * e
  rw [C.gram v w b c,C.gram v z b d,C.gram z w d c,← mul_assoc,mul_comm (pivot z w)]
  exact factorization d b c

theorem compatible (a : z ∈ disc) : ∀ x ∈ C.graph z, ∀ y ∈ C.graph z,
    account C.g (C.k z) (gap z) x y := by
  rintro _ (rfl|⟨v,b,rfl⟩) _ (rfl|⟨w,c,rfl⟩)
  · simp [account,C.ground,C.normal,C.normal']
  · simp [account,C.ground,C.normal]
  · simp [account,C.ground,C.normal']
  exact C.spend a b c

end Frame

end ModularTime.Comparison.Noise
end
