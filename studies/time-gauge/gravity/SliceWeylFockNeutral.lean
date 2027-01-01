import SliceWeylFockTower
import SliceWaveSharpNeutral
import TorusAntiWickPhysical

/-! # Kinematical identification and the translation constraint -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (AllMode neutral)
open Particles (flip_axis phase_zero)

def toAmbient : Space →ₗᵢ[ℂ] Quantum.AntiWick.Fock AllMode :=
  wavesOnly.comp tower.symm.toLinearIsometry

theorem ambient_coeff (v : Space) (μ : Multiset WaveMode) :
    toAmbient v (allSlots μ) = incl v (slots μ) := by
  change wavesOnly (tower.symm v) (allSlots μ) = _
  rw [wavesOnly_coeff,← tower_coeff,tower.apply_symm_apply]

theorem toAmbient_vacuum : toAmbient (embed ground) = Quantum.AntiWick.Infinite.vacuum.val := by
  change wavesOnly (tower.symm (embed ground)) = _
  rw [← tower_vacuum,tower.symm_apply_apply,wavesOnly_basis]
  rfl

theorem ambient_neutral_iff (v : Space) :
    toAmbient v ∈ neutral ↔ ∀ d, spatial d v = v := by
  constructor
  · intro hv d
    apply tower.symm.injective
    apply lp.ext
    funext μ
    have h := tower_space d (tower.symm v) μ
    rw [tower.apply_symm_apply] at h
    rw [h]
    by_cases hz : charge (slots μ) = 0
    · rw [hz,show angle 0 d = 0 by simp [angle],phase_zero,one_mul]
    have hu := hv (allSlots μ) (mt (slots_chargeless μ).mpr hz)
    change wavesOnly (tower.symm v) (allSlots μ) = 0 at hu
    rw [wavesOnly_coeff] at hu
    rw [hu,mul_zero]
  · intro hv ν hn
    by_cases hm : ν ∈ Set.range allSlots
    · obtain ⟨μ,rfl⟩ := hm
      obtain ⟨d,hd⟩ := flip_axis (mt (slots_chargeless μ).mp hn)
      have h := tower_space d (tower.symm v) μ
      rw [tower.apply_symm_apply,hv d,hd] at h
      change wavesOnly (tower.symm v) (allSlots μ) = 0
      rw [wavesOnly_coeff]
      linear_combination (1/2:ℂ) * h
    exact wavesOnly_zero (tower.symm v) hm

theorem ambient_neutral_flow (t : ℝ) {v : Space} (hv : toAmbient v ∈ neutral) :
    toAmbient (flow t v) ∈ neutral := by
  rw [ambient_neutral_iff] at hv ⊢
  intro d
  rw [← flow_spatial,hv d]

private theorem term_odd {a : Mode → ℂ} (h0 : ∀ i, a (0,i) = 0) (k : Momentum)
    (x : D) (hx : ∀ d, space d (j x) = j x) :
    ∃ d, space d (Particles.term (reindex a) k x) = -Particles.term (reindex a) k x := by
  by_cases hk : (code.symm k).1 = 0
  · have hz : reindex a k = 0 := by
      change a ((code.symm k).1,(code.symm k).2) = 0
      rw [hk,h0]
    exact ⟨0,by rw [Particles.term,hz,map_zero,zero_smul,zero_smul,zero_add,map_zero,neg_zero]⟩
  obtain ⟨d,hd⟩ := flip_axis hk
  refine ⟨d,?_⟩
  have hh : Particles.turn (spacePhase d) x = x := j.injective (hx d)
  have hs : ∀ l μ, spacePhase d (l ::ₘ μ) =
      angle (code.symm l).1 d + spacePhase d μ := by
    intro l μ
    rw [spacePhase,charge_cons,angle_plus,spacePhase]
  rw [Particles.term,space,map_add,map_smul,map_smul,Particles.raise_turn hs,
    Particles.lower_turn hs,hh,hd]
  rw [map_neg,map_one,neg_smul,neg_smul,one_smul,one_smul,smul_neg,smul_neg,neg_add]

/-- A single insertion with the homogeneous mode removed has zero matrix
elements between translation-invariant finite-particle vectors. -/
theorem neutral_matrix_zero {a : Mode → ℂ} (ha : Summable (fun k => ‖a k‖^2))
    (h0 : ∀ i, a (0,i) = 0) {x y : Core}
    (hx : toAmbient (embed x) ∈ neutral) (hy : toAmbient (embed y) ∈ neutral) :
    ⟪embed x,embed (radiation a ha h0 y)⟫_ℂ = 0 := by
  have hX (d : X) : space d (j (vector x)) = j (vector x) :=
    congrArg incl ((ambient_neutral_iff _).mp hx d)
  have hY (d : X) : space d (j (vector y)) = j (vector y) :=
    congrArg incl ((ambient_neutral_iff _).mp hy d)
  have h := (Particles.term_sum (reindex_sum ha) (vector y)).hasSum.mapL
    (innerSL ℂ (j (vector x)))
  refine h.unique (hasSum_zero.congr_fun fun k => ?_)
  change ⟪j (vector x),Particles.term (reindex a) k (vector y)⟫_ℂ = 0
  obtain ⟨d,hd⟩ := term_odd h0 k (vector y) hY
  have he := (space d).inner_map_map (j (vector x)) (Particles.term (reindex a) k (vector y))
  rw [hX d,hd,inner_neg_right] at he
  linear_combination (-1/2:ℂ) * he

/-- A nonzero packet leaves the neutral space already on the vacuum. -/
theorem leaves_neutral {a : Mode → ℂ} (ha : Summable (fun k => ‖a k‖^2))
    (h0 : ∀ i, a (0,i) = 0) (hne : a ≠ 0) :
    toAmbient (embed (radiation a ha h0 ground)) ∉ neutral := by
  intro h
  have hg : toAmbient (embed ground) ∈ neutral :=
    (ambient_neutral_iff _).mpr fun d => (ground_fixed 0 d).2
  have hz := neutral_matrix_zero ha h0 h hg
  have he : j (field a ha vacuum) = 0 :=
    inner_self_eq_zero.mp (show ⟪j (field a ha vacuum),j (field a ha vacuum)⟫_ℂ = 0 from hz)
  apply hne
  funext k
  rw [← vacuum_coeff ha,he]
  rfl

#print axioms toAmbient_vacuum
#print axioms ambient_neutral_iff
#print axioms ambient_neutral_flow
#print axioms neutral_matrix_zero
#print axioms leaves_neutral
end ADM.Slice.Tidal.Fock
