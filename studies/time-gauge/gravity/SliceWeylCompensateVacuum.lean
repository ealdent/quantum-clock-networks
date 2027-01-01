import SliceWeylCompensateField
import SliceWeylCompensateFlow

/-! # Vacuum two-point function with the energy of the axis reference -/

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

def singleOcc (m : Mode) : Occ := code m ::ₘ 0

theorem singleOcc_injective : Function.Injective singleOcc := by
  intro a b h
  simpa [singleOcc] using h

theorem single_price (m : Mode) :
    price (singleOcc m) = omega m.1 + ∑ i, |(m.1 i:ℝ)| := by
  simp only [price,singleOcc,total_cons,charge_cons,Equiv.symm_apply_apply]
  simp [total,charge]

variable {a b : Mode → ℂ} (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2)) (ha0 : OffAxis a) (hb0 : OffAxis b)

theorem one_support {μ : Occ} (hμ : μ ∉ range singleOcc) :
    j (field a ha vacuum) μ = 0 := by
  by_cases hz : μ = 0
  · subst μ
    exact (Quantum.AntiWick.basis_left 0 (j (field a ha vacuum))).symm.trans
      (vacuum_one_point ha)
  have he : μ.card ≠ 1 := by
    intro h
    obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp h
    exact hμ ⟨code.symm k,by simp [singleOcc]⟩
  have hg : 0 < μ.card := Multiset.card_pos.mpr hz
  have hv : Particles.Below 0 (j vacuum) := by
    intro ν hn
    rw [vacuum,Particles.vacuum,Particles.ket_coeff,if_neg (Multiset.card_pos.mp hn)]
  exact Particles.field_below (reindex_sum ha) (x:=vacuum) hv μ (by omega)

theorem priced_two_point_sum (t : ℝ) (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2)) (ha0 : OffAxis a) (hb0 : OffAxis b) :
    HasSum (fun m : Mode =>
      conj (a m) * phase (-((omega m.1 + ∑ i, |(m.1 i:ℝ)|) * t)) * b m)
      ⟪port (payloadField a ha ha0 payloadGround),
        pricedFlow t (port (payloadField b hb hb0 payloadGround))⟫_ℂ := by
  let x := port (payloadField a ha ha0 payloadGround)
  let y := port (payloadField b hb hb0 payloadGround)
  have hx : incl (keep x) = j (field a ha vacuum) := rfl
  have hy : incl (keep y) = j (field b hb vacuum) := rfl
  have h := lp.hasSum_inner (𝕜:=ℂ) (incl (keep x)) (incl (keep (pricedFlow t y)))
  refine ((singleOcc_injective.hasSum_iff (fun μ hμ => ?_)).mpr h).congr_fun fun m => ?_
  · dsimp only
    rw [hx,one_support ha hμ,inner_zero_left]
  rw [Function.comp_apply,priced_coeff,single_price,hx,hy,singleOcc,vacuum_coeff ha,
    vacuum_coeff hb,RCLike.inner_apply]
  ring

theorem priced_two_point (t : ℝ) (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2)) (ha0 : OffAxis a) (hb0 : OffAxis b) :
    ⟪port (payloadField a ha ha0 payloadGround),
      pricedFlow t (port (payloadField b hb hb0 payloadGround))⟫_ℂ =
      ∑' m, conj (a m) * phase (-((omega m.1 + ∑ i, |(m.1 i:ℝ)|) * t)) * b m :=
  (priced_two_point_sum t ha hb ha0 hb0).tsum_eq.symm

theorem physical_two_point (t : ℝ) (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2)) (ha0 : OffAxis a) (hb0 : OffAxis b) :
    ⟪compensate (port (payloadField a ha ha0 payloadGround)),
      flow t (compensate (port (payloadField b hb hb0 payloadGround)))⟫_ℂ =
      ∑' m, conj (a m) * phase (-((omega m.1 + ∑ i, |(m.1 i:ℝ)|) * t)) * b m := by
  rw [← compensate_flow]
  exact (LinearIsometry.inner_map_map (E:=↥Payload) (E':=Space) (𝕜:=ℂ) compensate _ _).trans
    (priced_two_point t ha hb ha0 hb0)

#print axioms priced_two_point_sum
#print axioms priced_two_point
#print axioms physical_two_point
end ADM.Slice.Tidal.Fock
