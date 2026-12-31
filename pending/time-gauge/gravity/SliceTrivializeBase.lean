import SliceEventsAction

/-! # Flat unitary transport and conjugation of invariant domains -/
noncomputable section
namespace ADM.Slice.Trivialize
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily Along)
open Endpoint.TwoSite (FitsAt Fits Pulses periodic probe)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}

/-- Transport A G sends a vector represented at G to its representation at A.
No topology on the space of surfaces, or continuity of transport, is used. -/
structure Transport (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  move : Surface → Surface → E ≃ₗᵢ[ℂ] E
  cocycle : ∀ A G C v, move A G (move G C v) = move A C v

namespace Transport

/-- Any family of changes of unitary coordinates supplies such a transport. -/
def ofGauge (W : Surface → E ≃ₗᵢ[ℂ] E) : Transport E where
  move A G := (W G).symm.trans (W A)
  cocycle A G C v := by simp

variable (T : Transport E)

@[simp] theorem refl (A : Surface) (v : E) : T.move A A v = v :=
  (T.move A A).injective (T.cocycle A A A v)

@[simp] theorem undo (A G : Surface) (v : E) : T.move A G (T.move G A v) = v :=
  (T.cocycle A G A v).trans (T.refl A v)

theorem reverse (A G : Surface) : (T.move A G).symm = T.move G A := by
  ext v
  exact (T.move A G).injective (by rw [LinearIsometryEquiv.apply_symm_apply,T.undo])

/-- Conversely a choice of anchor realizes the transport as a change of coordinates. -/
theorem gauge (C A G : Surface) :
    (ofGauge (fun R => T.move R C)).move A G = T.move A G := by
  ext v
  change T.move A C ((T.move G C).symm v) = _
  rw [T.reverse,T.cocycle]

/-- The zero surface is only a coordinate anchor and need not lie in the patch. -/
def pull : (Surface → E) ≃ₗ[ℂ] (Surface → E) where
  toFun Ψ A := T.move 0 A (Ψ A)
  invFun Φ A := T.move A 0 (Φ A)
  map_add' Ψ Φ := funext fun A => map_add (T.move 0 A) (Ψ A) (Φ A)
  map_smul' c Ψ := funext fun A => map_smul (T.move 0 A) c (Ψ A)
  left_inv Ψ := funext fun A => T.undo A 0 (Ψ A)
  right_inv Φ := funext fun A => T.undo 0 A (Φ A)

def space (𝒟 : Submodule ℂ (Surface → E)) : Submodule ℂ (Surface → E) :=
  𝒟.map T.pull.toLinearMap

def coord (𝒟 : Submodule ℂ (Surface → E)) : ↥𝒟 ≃ₗ[ℂ] ↥(T.space 𝒟) :=
  T.pull.submoduleMap 𝒟

theorem coord_apply (Ψ : ↥𝒟) (A : Surface) :
    (T.coord 𝒟 Ψ).val A = T.move 0 A (Ψ.val A) := rfl

theorem coord_symm (Φ : ↥(T.space 𝒟)) (A : Surface) :
    ((T.coord 𝒟).symm Φ).val A = T.move A 0 (Φ.val A) := rfl

def gen (K : Module.End ℂ ↥𝒟) : Module.End ℂ ↥(T.space 𝒟) := (T.coord 𝒟).conj K

theorem gen_coord (K : Module.End ℂ ↥𝒟) (Ψ : ↥𝒟) :
    T.gen K (T.coord 𝒟 Ψ) = T.coord 𝒟 (K Ψ) := by
  rw [gen,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

theorem gen_apply (K : Module.End ℂ ↥𝒟) (Φ : ↥(T.space 𝒟)) (A : Surface) :
    (T.gen K Φ).val A = T.move 0 A ((K ((T.coord 𝒟).symm Φ)).val A) := rfl

theorem bracket (K L : Module.End ℂ ↥𝒟) :
    T.gen (K*L-L*K) = T.gen K * T.gen L - T.gen L * T.gen K := by
  apply LinearMap.ext
  intro Φ
  obtain ⟨Ψ,rfl⟩ := (T.coord 𝒟).surjective Φ
  simp only [T.gen_coord,LinearMap.sub_apply,Module.End.mul_apply,map_sub]

theorem defect (K L R : Module.End ℂ ↥𝒟) :
    T.gen (K*L-L*K-R) = T.gen K * T.gen L - T.gen L * T.gen K - T.gen R := by
  apply LinearMap.ext
  intro Φ
  obtain ⟨Ψ,rfl⟩ := (T.coord 𝒟).surjective Φ
  simp only [T.gen_coord,LinearMap.sub_apply,Module.End.mul_apply,map_sub]

#print axioms ofGauge
#print axioms gauge
#print axioms gen_coord
#print axioms bracket
#print axioms defect
end Transport
end ADM.Slice.Trivialize
