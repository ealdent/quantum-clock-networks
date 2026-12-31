import SliceWeylLiftLimit

/-! # Exact transport of observables onto the neutral finite-particle domain -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Lift
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

namespace Reserve
variable {E : ℕ → Occ → Occ} (h : Reserve E)

/-- The physical encoding of the original radiative core. -/
def put (R : ℕ) : Core →ₗᵢ[ℂ] ↥neutral := (h.physical R).comp embed

theorem put_val (R : ℕ) (v : Core) :
    (h.put R v).val = toAmbient (embed (h.onCore R v)) := rfl

def live (R : ℕ) : Submodule ℂ ↥neutral := LinearMap.range (h.put R).toLinearMap

private theorem put_inj (R : ℕ) : Function.Injective (h.put R).toLinearMap := by
  intro x y he
  apply embed.injective
  apply (h.seat R).injective
  apply toAmbient.injective
  exact congrArg Subtype.val he

def identify (R : ℕ) : Core ≃ₗ[ℂ] ↥(h.live R) :=
  LinearEquiv.ofInjective (h.put R).toLinearMap (h.put_inj R)

theorem identify_apply (R : ℕ) (v : Core) :
    (h.identify R v).val = h.physical R (embed v) := rfl

theorem identify_inner (R : ℕ) (x y : Core) :
    ⟪(h.identify R x).val,(h.identify R y).val⟫_ℂ = ⟪embed x,embed y⟫_ℂ :=
  LinearIsometry.inner_map_map (E:=Space) (E':=↥neutral) (𝕜:=ℂ) (h.physical R) _ _

theorem physical_closed (R : ℕ) : IsClosed (range (h.physical R)) :=
  (h.physical R).isometry.isClosedEmbedding.isClosed_range

theorem live_dense (R : ℕ) :
    closure (h.live R : Set ↥neutral) = range (h.physical R) := by
  change closure (range (h.physical R ∘ embed)) = range (h.physical R)
  rw [range_comp,(h.physical R).isometry.isClosedEmbedding.closure_image_eq,
    core_dense.closure_range,image_univ]

/-- Every encoded occupation lies in the ordinary finite-particle domain
exactly when the input does. No restriction on mode support is used. -/
theorem live_iff (R : ℕ) (x : Space) :
    h.physical R x ∈ h.live R ↔ h.seat R x ∈ core := by
  rw [h.seat_core]
  constructor
  · rintro ⟨y,hy⟩
    have he : embed y = x := (h.physical R).injective hy
    exact he ▸ y.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

def transfer (R : ℕ) (A : Module.End ℂ Core) : Module.End ℂ ↥(h.live R) :=
  (h.identify R).conj A

theorem transfer_apply (R : ℕ) (A : Module.End ℂ Core) (v : Core) :
    h.transfer R A (h.identify R v) = h.identify R (A v) := by
  rw [transfer,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

theorem transfer_mul (R : ℕ) (A B : Module.End ℂ Core) (v : ↥(h.live R)) :
    h.transfer R (A * B) v = h.transfer R A (h.transfer R B v) := by
  obtain ⟨x,rfl⟩ := (h.identify R).surjective v
  rw [h.transfer_apply,h.transfer_apply,h.transfer_apply,Module.End.mul_apply]

/-- Evolution restricted to the encoded core, expressed in neutral coordinates. -/
def advance (R : ℕ) (t : ℝ) : Module.End ℂ ↥(h.live R) :=
  h.transfer R (coreMove (relative E R) t).toLinearMap

theorem advance_apply (R : ℕ) (t : ℝ) (x : Core) :
    h.advance R t (h.identify R x) = h.identify R (coreMove (relative E R) t x) :=
  h.transfer_apply _ _ _

theorem advance_physical (R : ℕ) (t : ℝ) (x : Core) :
    (h.advance R t (h.identify R x)).val.val =
      phase (6*(R:ℝ)*t) • toAmbient (flow t (embed (h.onCore R x))) := by
  rw [h.advance_apply,h.identify_apply,coreMove_val,h.onCore_val]
  exact h.physical_flow R t (embed x)

def observe (R : ℕ) (a : Mode → ℂ) (ha : Summable (fun k => ‖a k‖^2))
    (h0 : ∀ i, a (0,i) = 0) : Module.End ℂ ↥(h.live R) :=
  h.transfer R (radiation a ha h0)

variable {a b : Mode → ℂ} (R : ℕ) (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2)) (ha0 : ∀ i, a (0,i) = 0) (hb0 : ∀ i, b (0,i) = 0)

theorem observe_apply (x : Core) :
    h.observe R a ha ha0 (h.identify R x) = h.identify R (radiation a ha ha0 x) :=
  h.transfer_apply _ _ _

theorem observe_sym (x y : ↥(h.live R)) :
    ⟪(h.observe R a ha ha0 x).val,y.val⟫_ℂ =
      ⟪x.val,(h.observe R a ha ha0 y).val⟫_ℂ := by
  obtain ⟨x,rfl⟩ := (h.identify R).surjective x
  obtain ⟨y,rfl⟩ := (h.identify R).surjective y
  rw [h.observe_apply,h.observe_apply,h.identify_inner,h.identify_inner,radiation_sym]

theorem observe_comm {d : ℂ}
    (hd : HasSum (fun k => conj (a k)*b k - conj (b k)*a k) d) (x : ↥(h.live R)) :
    h.observe R a ha ha0 (h.observe R b hb hb0 x) -
    h.observe R b hb hb0 (h.observe R a ha ha0 x) = d • x := by
  obtain ⟨x,rfl⟩ := (h.identify R).surjective x
  simp only [h.observe_apply]
  rw [← map_sub,← Module.End.mul_apply,← Module.End.mul_apply,← LinearMap.sub_apply,
    radiation_comm ha hb ha0 hb0 hd,LinearMap.smul_apply,Module.End.one_apply,map_smul]

theorem observe_two_point :
    ⟪(h.identify R ground).val,
      (h.observe R a ha ha0 (h.observe R b hb hb0 (h.identify R ground))).val⟫_ℂ =
      ∑' k, conj (a k) * b k := by
  rw [h.observe_apply,h.observe_apply,h.identify_inner,radiation_two_point]

#print axioms live_dense
#print axioms live_iff
#print axioms advance_physical
#print axioms observe_sym
#print axioms observe_comm
#print axioms observe_two_point

end Reserve
end ADM.Slice.Tidal.Fock.Lift
