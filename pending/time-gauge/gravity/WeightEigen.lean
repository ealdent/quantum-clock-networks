import WeightGenerators
import WeightOrderSquares

/-! # A single normal eigen-equation with positivity on squares

Testing the equation against the conjugate of the centred potential
annihilates its squared modulus. Consequently the kinetic part must
vanish separately on every test. No spatial constraint is assumed. -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ OrderTest
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

variable {G : L → Prop} {u : Interaction} {Λ : ℝ} {N : R} {c : ℂ}
  {ℓ : ↥(domain G) →ₗ[ℂ] ℂ}

def Solves (ℓ : ↥(domain G) →ₗ[ℂ] ℂ) (u : Interaction) (Λ : ℝ) (N : R) (c : ℂ) :=
  ∀ p : domain G, ∃ h : H u Λ N p.val ∈ domain G, ℓ ⟨_,h⟩ = c * ℓ p

theorem solves_zero {r : L → ℝ} (h : Stable G r) (u : Interaction) (Λ : ℝ) (N : R) :
    Solves (evalAt h.consistent) u Λ N 0 :=
  fun p => ⟨(h.normal_silent u Λ N p.property).mem,
    ((h.normal_silent u Λ N p.property).value _).trans (zero_mul _).symm⟩

theorem map_difference (l : ↥(domain G) →ₗ[ℂ] ℂ) (a b : domain G) :
    l (a-b) = l a - l b := by
  have e : a-b = a + (-1 : ℂ) • b := by
    apply OrderTest.ext
    intro z
    change a.val.val z - b.val.val z = a.val.val z + (-1:ℂ) * b.val.val z
    ring
  rw [e,map_add,map_smul,smul_eq_mul,neg_one_mul,sub_eq_add_neg]

namespace Solves
variable (h : Solves ℓ u Λ N c)

include h in
theorem potential_mem : atom (normal u Λ N).U ∈ domain G := by
  have e := (h (start G)).choose
  change H u Λ N seed ∈ domain G at e
  rwa [H_base,LinearMap.add_apply,gravK_seed,zero_add,mult_seed] at e

def potential : domain G := ⟨atom (normal u Λ N).U,h.potential_mem⟩
def centered : domain G := h.potential - c • start G

theorem potential_val (z : Q) :
    h.potential.val.val z = (region.calculus.value z (normal u Λ N).U : ℂ) :=
  atom_apply _ z

theorem adj_centered :
    adj h.centered = h.potential - conj c • start G := by
  apply OrderTest.ext
  intro z
  simp only [adj_val,centered,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,map_sub,h.potential_val,Complex.conj_ofReal,
    start,seed_apply,mul_one]

theorem times_centered (p : domain G) :
    (times h.centered p).val = mult (normal u Λ N).U p.val - c • p.val := by
  apply Subtype.ext
  funext z
  rw [times_val,centered,Submodule.coe_sub,Submodule.coe_sub,Pi.sub_apply,
    Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,Pi.smul_apply,
    h.potential_val,Submodule.coe_sub,Pi.sub_apply,mult_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply]
  simp only [start,seed_apply,smul_eq_mul]
  ring

theorem shift (p : domain G) (hK : gravK N p.val = 0) : ℓ (times h.centered p) = 0 := by
  obtain ⟨hp,eq⟩ := h p
  have e : times h.centered p = (⟨_,hp⟩ : domain G) - c • p := by
    apply Subtype.ext
    rw [times_centered,Submodule.coe_sub,Submodule.coe_smul_of_tower]
    change _ = H u Λ N p.val - _
    rw [H_base,LinearMap.add_apply,hK,zero_add]
  rw [e,map_difference,eq,map_smul,smul_eq_mul,sub_self]

theorem square_zero : ℓ (square h.centered) = 0 := by
  have e : square h.centered = times h.centered (adj h.centered) :=
    Subtype.ext (waveMul_comm _ _)
  rw [e]
  apply h.shift
  rw [adj_centered,Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul]
  change gravK N (atom _) - _ • gravK N seed = 0
  rw [gravK_atom,gravK_seed,smul_zero,sub_zero]

theorem centered_null (hs : SquarePositive ℓ) (p : domain G) :
    ℓ (times h.centered p) = 0 := by
  have a : adj (adj h.centered) = h.centered := by
    apply OrderTest.ext
    intro z
    rw [adj_val,adj_val,starRingEnd_self_apply]
  have z : square (adj h.centered) = square h.centered := by
    rw [square,a,square]
    exact Subtype.ext (waveMul_comm _ _)
  have e := hs.radical (show ℓ (square (adj h.centered)) = 0 by rw [z,h.square_zero]) p
  rwa [a] at e

include h in
theorem kinetic (hs : SquarePositive ℓ) (p : domain G) :
    ∃ hp : gravK N p.val ∈ domain G, ℓ ⟨_,hp⟩ = 0 := by
  obtain ⟨hp,eq⟩ := h p
  let t : domain G := (⟨_,hp⟩ : domain G) - c • p - times h.centered p
  have e : gravK N p.val = t.val := by
    unfold t
    rw [Submodule.coe_sub,Submodule.coe_sub,Submodule.coe_smul_of_tower,times_centered]
    change _ = H u Λ N p.val - _ - _
    rw [H_base,LinearMap.add_apply]
    abel
  rw [e]
  refine ⟨t.property,?_⟩
  change ℓ t = 0
  unfold t
  rw [map_difference,map_difference,eq,map_smul,smul_eq_mul,
    h.centered_null hs,sub_self,sub_zero]

#print axioms potential_mem
#print axioms shift
#print axioms square_zero
#print axioms centered_null
#print axioms kinetic
end Solves
end ADM.Quantum.Weight
