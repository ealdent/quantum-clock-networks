import SliceWeylFock

/-! # The closed off-axis payload and its finite-particle domain -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 300000

open Quantum.AntiWick.Infinite (neutral)

open Quantum.AntiWick (basis_left)
open Particles (ket ket_coeff eval_continuous)

def isAxis (k : Momentum) : Prop := ∃ i : Fin 3, ∀ j, j ≠ i → k j = 0

theorem axis_zero : isAxis 0 := ⟨0,fun _ _ => rfl⟩

def OffAxis (a : Mode → ℂ) : Prop := ∀ k, isAxis k.1 → a k = 0

theorem OffAxis.zero {a : Mode → ℂ} (h : OffAxis a) (i : Fin 2) : a (0,i) = 0 :=
  h (0,i) axis_zero

def AxisFree (μ : Occ) : Prop := ∀ k ∈ μ, ¬isAxis (code.symm k).1

theorem axisFree_zero : AxisFree 0 := by simp [AxisFree]

theorem AxisFree.noZero {μ : Occ} (h : AxisFree μ) : ¬HasZero μ := by
  rintro ⟨k,hk,h0⟩
  exact h k hk (h0.symm ▸ axis_zero)

def offSupport : Submodule ℂ H where
  carrier := {v | ∀ μ : Occ, ¬AxisFree μ → v μ = 0}
  zero_mem' _ _ := rfl
  add_mem' {v w} hv hw μ h := by change v μ + w μ = 0; rw [hv μ h,hw μ h,add_zero]
  smul_mem' z v hv μ h := by change z • v μ = 0; rw [hv μ h,smul_zero]

theorem offSupport_closed : IsClosed (offSupport : Set H) := by
  change IsClosed {v : H | ∀ μ : Occ, ¬AxisFree μ → v μ = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun μ => isClosed_iInter fun _ =>
    isClosed_eq (eval_continuous μ) continuous_const

/-- All axis oscillators are vacant. The number of off-axis quanta is unrestricted. -/
def Payload : Submodule ℂ Space := offSupport.comap incl.toLinearMap

theorem payload_closed : IsClosed (Payload : Set Space) :=
  offSupport_closed.preimage incl.continuous

instance payload_complete : CompleteSpace Payload := payload_closed.completeSpace_coe

abbrev keep : ↥Payload →ₗᵢ[ℂ] Space := Payload.subtypeₗᵢ
def payloadCore : Submodule ℂ ↥Payload := core.comap keep.toLinearMap
abbrev PCore := ↥payloadCore
abbrev port : PCore →ₗᵢ[ℂ] ↥Payload := payloadCore.subtypeₗᵢ
def inCore (x : PCore) : Core := ⟨keep (port x),x.property⟩

theorem inCore_inj : Function.Injective inCore := fun _ _ h =>
  port.injective (keep.injective (congrArg embed h))

theorem payload_zero (x : ↥Payload) {μ : Occ} (hm : ¬AxisFree μ) :
    incl (keep x) μ = 0 := x.property μ hm

def payloadKet {μ : Occ} (h : AxisFree μ) : PCore :=
  ⟨⟨⟨j (ket μ),ket_mem h.noZero⟩,by
    intro ν hn
    change j (ket μ) ν = 0
    rw [j,ket_coeff,if_neg (show ν ≠ μ from fun e => hn (e.symm ▸ h))]⟩,(ket μ).property⟩

def payloadGround := payloadKet axisFree_zero

private theorem totality {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (r : E → Prop) (hz : r 0)
    (ha : ∀ x y, r x → r y → r (x+y)) (hs : ∀ c : ℂ, ∀ v, r v → r (c • v))
    (h : ∀ v : E, (∀ x, r x → ⟪x,v⟫_ℂ=0) → v=0) : Dense {x | r x} := by
  let p : Submodule ℂ E := { carrier := {x | r x}, zero_mem' := hz, add_mem' := fun {x y} => ha x y, smul_mem' := hs }
  have ho : pᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    exact (h v ((p.mem_orthogonal v).mp hv))
  intro v
  change v ∈ closure (p : Set E)
  rw [← Submodule.topologicalClosure_coe,← p.orthogonal_orthogonal_eq_closure,
    ho,Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

theorem payload_dense : DenseRange port := by
  change Dense (range port)
  rw [show range port = (payloadCore : Set ↥Payload) from Subtype.range_val]
  refine totality (E:=↥Payload) (fun v => v ∈ payloadCore) payloadCore.zero_mem
    (fun _ _ => payloadCore.add_mem) (fun c _ => payloadCore.smul_mem c) fun v hv => ?_
  apply keep.injective
  apply incl.injective
  rw [map_zero,map_zero]
  apply lp.ext
  funext μ
  by_cases hm : AxisFree μ
  · exact (basis_left μ (incl (keep v))).symm.trans
      (hv (port (payloadKet hm)) (payloadKet hm).property)
  exact payload_zero v hm

#print axioms payload_closed
#print axioms payload_dense
end ADM.Slice.Tidal.Fock
