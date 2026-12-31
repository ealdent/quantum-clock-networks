import SliceWeylCompensateBase

/-! # Stability of off-axis wave packets and their exact field commutator -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

open Particles (lower_apply raise_apply)

variable {a b : Mode → ℂ}

theorem offSupport_mem (ha : Summable (fun k => ‖a k‖^2))
    (h0 : OffAxis a) {v : D} (hv : j v ∈ offSupport) :
    j (field a ha v) ∈ offSupport := by
  refine offSupport_closed.mem_of_tendsto (Particles.field_limit (reindex_sum ha) v)
    (Eventually.of_forall fun s => ?_)
  rw [Particles.trunc_apply]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : isAxis (code.symm k).1
  · have hz : reindex a k = 0 := h0 _ hk
    rw [Particles.term,hz,map_zero,zero_smul,zero_smul,zero_add]
    exact offSupport.zero_mem
  apply offSupport.add_mem
  · apply offSupport.smul_mem
    intro μ hμ
    have hn : ¬AxisFree (μ.erase k) := by
      intro h
      apply hμ
      intro l hl
      by_cases he : l = k
      · exact he.symm ▸ hk
      exact h l ((Multiset.mem_erase_of_ne he).mpr hl)
    rw [raise_apply,show Particles.j v (μ.erase k) = 0 from hv _ hn,mul_zero]
  · apply offSupport.smul_mem
    intro μ hμ
    have hn : ¬AxisFree (k ::ₘ μ) := fun h => hμ fun l hl =>
      h l (Multiset.mem_cons_of_mem hl)
    rw [lower_apply,show Particles.j v (k ::ₘ μ) = 0 from hv _ hn,mul_zero]

theorem payload_preserves (ha : Summable (fun k => ‖a k‖^2))
    (h0 : OffAxis a) (x : Core) (hx : embed x ∈ Payload) :
    embed (radiation a ha h0.zero x) ∈ Payload :=
  offSupport_mem ha h0 (v:=vector x) hx

def payloadField (a : Mode → ℂ) (ha : Summable (fun k => ‖a k‖^2))
    (h0 : OffAxis a) : Module.End ℂ PCore where
  toFun x := ⟨⟨embed (radiation a ha h0.zero (inCore x)),
    payload_preserves ha h0 (inCore x) (port x).property⟩,
      (radiation a ha h0.zero (inCore x)).property⟩
  map_add' x y := by
    apply inCore_inj
    exact map_add (radiation a ha h0.zero) (inCore x) (inCore y)
  map_smul' c x := by
    apply inCore_inj
    exact map_smul (radiation a ha h0.zero) c (inCore x)

variable (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2))
    (ha0 : OffAxis a) (hb0 : OffAxis b)

theorem payload_apply (x : PCore) :
    inCore (payloadField a ha ha0 x) = radiation a ha ha0.zero (inCore x) := rfl

theorem payload_sym (x y : PCore) :
    ⟪port (payloadField a ha ha0 x),port y⟫_ℂ =
      ⟪port x,port (payloadField a ha ha0 y)⟫_ℂ :=
  radiation_sym ha ha0.zero (inCore x) (inCore y)

local instance : Ring (Module.End ℂ PCore) :=
  Module.End.instRing (R:=ℂ) (N₁:=PCore)

theorem payload_comm {d : ℂ} (hd : HasSum (fun k => conj (a k)*b k - conj (b k)*a k) d) :
    payloadField a ha ha0 * payloadField b hb hb0 -
    payloadField b hb hb0 * payloadField a ha ha0 = d • (1:Module.End ℂ PCore) := by
  apply LinearMap.ext
  intro x
  apply inCore_inj
  exact DFunLike.congr_fun (radiation_comm ha hb ha0.zero hb0.zero hd) (inCore x)

theorem payload_comm_apply {d : ℂ}
    (hd : HasSum (fun k => conj (a k)*b k - conj (b k)*a k) d) (x : PCore) :
    payloadField a ha ha0 (payloadField b hb hb0 x) -
      payloadField b hb hb0 (payloadField a ha ha0 x) = d • x :=
  DFunLike.congr_fun (payload_comm ha hb ha0 hb0 hd) x

theorem payload_two_point :
    ⟪port payloadGround,port (payloadField a ha ha0 (payloadField b hb hb0 payloadGround))⟫_ℂ =
      ∑' k, conj (a k)*b k := radiation_two_point ha hb ha0.zero hb0.zero

#print axioms payload_preserves
#print axioms payload_sym
#print axioms payload_comm
#print axioms payload_two_point
end ADM.Slice.Tidal.Fock
