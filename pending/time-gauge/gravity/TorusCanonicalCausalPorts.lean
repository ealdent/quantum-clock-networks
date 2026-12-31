import TorusCanonicalKick
import TorusGravitonSampleBound
import SlicePointerQubit

/-! # Two physical orders, coherently controlled by a single qubit -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}


open ADM.Slice.Pointer (Gate Ports circuit circuit_formula)
open ADM.Slice.Block (join)
variable {U V : End} {ζ : ℂ}

/-- A unitary system operator used as an arm of the controlled circuit. -/
def gate (hu : U ∈ unitary End) : Gate ↥neutral where
  toFun := U
  invFun := (star U : End)
  left_inv x := by rw [← ContinuousLinearMap.mul_apply,(unitary.mem_iff.mp hu).1];rfl
  right_inv x := by rw [← ContinuousLinearMap.mul_apply,(unitary.mem_iff.mp hu).2];rfl
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := U.norm_map_iff_adjoint_comp_self.mpr (by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact (unitary.mem_iff.mp hu).1)

theorem apply_norm (hu : U ∈ unitary End) (x : ↥neutral) : ‖U x‖ = ‖x‖ :=
  (gate hu).norm_map x

/-- Pulse U then V on the second arm, and in reverse order on the first.
A chosen reference phase ζ is inserted in the second arm. -/
def controlled (hu : U ∈ unitary End) (hv : V ∈ unitary End) (hz : ‖ζ‖ = 1) :
    Gate (Ports ↥neutral) :=
  circuit (gate ((unitary End).mul_mem hu hv))
    ((gate ((unitary End).mul_mem hv hu)).trans (ADM.Slice.Pointer.phase ζ hz))

/-- The two amplitudes after the second Hadamard. Port 1 is dark for
commuting U and V with reference phase one. -/
def arm (U V : End) (ζ : ℂ) (i : Fin 2) : End :=
  if i = 0 then (1/2:ℂ) • (U*V + ζ • (V*U))
    else (1/2:ℂ) • (U*V - ζ • (V*U))

theorem arm_zero (U V : End) (ζ : ℂ) :
    arm U V ζ 0 = (1/2:ℂ) • (U*V + ζ • (V*U)) := if_pos rfl

theorem arm_one (U V : End) (ζ : ℂ) :
    arm U V ζ 1 = (1/2:ℂ) • (U*V - ζ • (V*U)) := if_neg (by decide)

theorem controlled_apply (hu : U ∈ unitary End) (hv : V ∈ unitary End) (hz : ‖ζ‖ = 1)
    (x : ↥neutral) : controlled hu hv hz (join x 0) =
      join (arm U V ζ 0 x) (arm U V ζ 1 x) := by
  rw [controlled,circuit_formula,arm_zero,arm_one]
  rfl

def effect (U V : End) (ζ : ℂ) (i : Fin 2) : End := star (arm U V ζ i) * arm U V ζ i

theorem born (U V : End) (ζ : ℂ) (i : Fin 2) (x : ↥neutral) :
    ev x (effect U V ζ i) = ‖arm U V ζ i x‖^2 := by
  rw [effect,ev_eq,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  change ((‖arm U V ζ i x‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem dark_port (U V : End) (ζ : ℂ) (x : ↥neutral) :
    ev x (effect U V ζ 1) = ‖(U*V) x - ζ • (V*U) x‖^2/4 := by
  rw [born,arm_one,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,norm_smul,mul_pow,norm_div,norm_one,Complex.norm_ofNat]
  ring

private theorem scale_prod (α : ℂ) (A : End) :
    star (α • A) * (α • A) = (conj α * α) • (star A * A) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [star_smul,Complex.star_def]
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  rw [mul_comm α]

private theorem parallel_total {A B : End} (ha : star A * A = 1) (hb : star B * B = 1) :
    star ((1/2:ℂ) • (A+B)) * ((1/2:ℂ) • (A+B)) +
      star ((1/2:ℂ) • (A-B)) * ((1/2:ℂ) • (A-B)) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_left ℂ fun y => ?_
  have hinner (T : End) (hT : star T * T = 1) : ⟪T y,T x⟫_ℂ = ⟪y,x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply,hT,ContinuousLinearMap.one_apply]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,inner_add_right,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,inner_add_left,
    inner_sub_left,inner_sub_right,hinner A ha,hinner B hb,map_div₀,map_one,map_ofNat]
  ring

theorem order_povm (hu : U ∈ unitary End) (hv : V ∈ unitary End) (hz : ‖ζ‖ = 1) :
    IsPOVM (effect U V ζ) := by
  refine ⟨fun i => ?_,fun i x => ?_,?_⟩
  · unfold IsSelfAdjoint effect
    erw [star_mul (star (arm U V ζ i)) (arm U V ζ i)]
    erw [star_star (arm U V ζ i)]
  · rw [born]
    exact sq_nonneg _
  rw [Fin.sum_univ_two,effect,effect,arm_zero,arm_one]
  refine parallel_total (unitary.mem_iff.mp ((unitary End).mul_mem hu hv)).1 ?_
  rw [scale_prod,(unitary.mem_iff.mp ((unitary End).mul_mem hv hu)).1,
    Complex.conj_mul',hz,Complex.ofReal_one,one_pow,one_smul]

#print axioms apply_norm
#print axioms arm_zero
#print axioms arm_one
#print axioms controlled_apply
#print axioms born
#print axioms dark_port
#print axioms order_povm

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
