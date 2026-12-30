import GowdyBeamSharp

/-! # The charge projector uses no temporal endpoints and commutes with the exact propagator -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical
variable {B C : Prescription} (H : Strict B) (G : Strict C)
  (i : ℕ) (U : Set ℝ)

def fluxProject (H : Strict B) (i : ℕ) (U : Set ℝ) :=
  Coordinates.spectral H.eigenbasis (signed i) U

theorem flux_charged {x : fixed} {q : ℝ} (hx : Charges.Has i q x) :
    fluxProject H i U x =
      if -(freq i)*q/circumference ∈ U then x else 0 := by
  apply Coordinates.ext H.eigenbasis
  intro z
  rw [fluxProject,Coordinates.spectral,Coordinates.band_coeff]
  by_cases he : ⟪H.eigenbasis z,x⟫_ℂ = 0
  · split_ifs <;> simp [Set.indicator,he]
  have hz := Charges.compatible (Charges.basis_charge H z i) hx he
  split_ifs with h
  · rw [Set.indicator_of_mem]
    simpa only [Set.mem_preimage,signed,chargeAt,hz] using h
  · rw [Set.indicator_of_notMem,inner_zero_right]
    simpa only [Set.mem_preimage,signed,chargeAt,hz] using h

theorem flux_independent : fluxProject H i U = fluxProject G i U := by
  apply ContinuousLinearMap.ext
  intro x
  apply Coordinates.ext H.eigenbasis
  intro z
  change ⟪H.eigenbasis z,fluxProject H i U x⟫_ℂ = ⟪H.eigenbasis z,fluxProject G i U x⟫_ℂ
  have he := Charges.basis_charge H z i
  have hw : fluxProject H i U (H.eigenbasis z) = fluxProject G i U (H.eigenbasis z) :=
    (flux_charged H i U he).trans (flux_charged G i U he).symm
  exact ((Coordinates.band_self _ _ _ _).symm.trans
    (congrArg (fun v : fixed => ⟪v,x⟫_ℂ) hw)).trans (Coordinates.band_self _ _ _ _)

theorem joint_projectors (S : Set ℕ) (V : Set ℝ) (x : fixed) :
    fluxProject G i U (resolved H S V x) = resolved H S V (fluxProject G i U x) := by
  rw [flux_independent G H i U]
  unfold fluxProject resolved Coordinates.spectral
  rw [Coordinates.band_inter,Coordinates.band_inter,Set.inter_comm]

theorem flux_transport (s t : Time) (x : fixed) :
    fluxProject H i U (Physical.evolve s t x) = Physical.evolve s t (fluxProject H i U x) := by
  let T := (Physical.evolve s t).toContinuousLinearEquiv.toContinuousLinearMap
  let P := fluxProject H i U
  have he := Coordinates.hasSum H.eigenbasis x
  refine ((he.mapL (P.comp T)).congr_fun ?_).unique (he.mapL (T.comp P))
  intro z
  have hq := Charges.basis_charge H z i
  have hq' : Charges.Has i (Circular.charge (z.val i)) (Physical.evolve s t (H.eigenbasis z)) := by
    intro δ
    rw [evolve_val,evolution_rotate,hq δ,map_smul]
  change T (P (_ • H.eigenbasis z)) = P (T (_ • H.eigenbasis z))
  rw [map_smul,map_smul,map_smul,map_smul]
  apply congrArg (fun v : fixed => ⟪H.eigenbasis z,x⟫_ℂ • v)
  change Physical.evolve s t (fluxProject H i U _) = fluxProject H i U (Physical.evolve s t _)
  rw [flux_charged H i U hq,flux_charged H i U hq']
  split_ifs <;> simp

theorem charge_conserved (s t : Time) (x : fixed) :
    chargeLaw H i (Physical.evolve s t x) = chargeLaw G i x := by
  refine Measure.ext fun S hS => ?_
  rw [chargeLaw,chargeLaw,Coordinates.born _ _ _ hS,Coordinates.born _ _ _ hS]
  change ENNReal.ofReal (‖fluxProject H i S (Physical.evolve s t x)‖^2) =
    ENNReal.ofReal (‖fluxProject G i S x‖^2)
  rw [flux_transport,LinearIsometryEquiv.norm_map,flux_independent H G i S]

#print axioms flux_independent
#print axioms joint_projectors
#print axioms charge_conserved

end ADM.Gowdy.Beam
