import SplitBoostCoords
import VolumeLawADM

/-! # An exact action on the ADM configuration space and its volume weights -/
noncomputable section
namespace ADM.Split.Finite.GNS.Boost
open Real TorusSpace VolumeLaw Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3000

open Quantum (Q g)

/-- Pull back both the metric and the scalar field. -/
def config (t : ℝ) : Q → Q := VolumeLaw.pullConfig (valid t) 0

def density (t : ℝ) : Volume → Volume := Volume.pull (coords t) (J_pos t) (σ_pos t)

theorem density_val (t : ℝ) (ρ : Volume) :
    (density t ρ).val = (coords t).J * (coords t).σ ρ.val := rfl

theorem density_zero (ρ : Volume) : density 0 ρ = ρ := by
  apply Volume.ext
  rw [density_val,J_zero,σ_zero,one_mul]

theorem density_add (s t : ℝ) (ρ : Volume) : density (s+t) ρ = density s (density t ρ) := by
  apply Volume.ext
  rw [density_val,density_val,density_val,J_add,σ_add,map_mul,mul_assoc]

theorem density_ne (ρ : Volume) {t : ℝ} (ht : t ≠ 0) : ρ ≠ density t ρ :=
  fun h => moved ρ ht (congrArg Volume.val h)

theorem density_injective (ρ : Volume) : Function.Injective (fun t => density t ρ) := by
  intro s t e
  dsimp only at e
  by_contra h
  apply density_ne ρ (sub_ne_zero.mpr h)
  rw [sub_eq_add_neg,add_comm,density_add,e,←density_add,neg_add_cancel,density_zero]

theorem config_q (t : ℝ) (z : Q) (i j : I) : (g (config t z)).q i j =
    (coords t).σ ((g z).q i j) *
      (if i = 0 then (coords t).J else 1) * (if j = 0 then (coords t).J else 1) := rfl

theorem config_phi (t : ℝ) (z : Q) : Quantum.phi (config t z) = (coords t).σ (Quantum.phi z) :=
  rfl

private theorem config_ext {z w : Q} (hq : (g z).q = (g w).q)
    (hp : Quantum.phi z = Quantum.phi w) : z = w := by
  apply Subtype.ext
  rw [←Quantum.data_eq z,←Quantum.data_eq w,hq,hp]

theorem config_zero (z : Q) : config 0 z = z := by
  apply config_ext
  · funext i j
    simp [config_q,σ_zero,J_zero]
  rw [config_phi,σ_zero]

theorem config_add (s t : ℝ) (z : Q) : config (s+t) z = config s (config t z) := by
  apply config_ext
  · funext i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [config_q,hi,hj,σ_add,J_add] <;> ring
  rw [config_phi,config_phi,config_phi,σ_add]

theorem config_volume (t : ℝ) (z : Q) :
    Volume.ofConfig (config t z) = density t (Volume.ofConfig z) := by
  apply Volume.ext
  rw [Volume.ofConfig_val,config,pullConfig_volume,density_val,mul_comm]
  rfl

theorem config_injective (z : Q) : Function.Injective (fun t => config t z) := by
  intro s t h
  apply density_injective (Volume.ofConfig z)
  dsimp only at h ⊢
  rw [←config_volume,←config_volume,h]

theorem metric_transport (t : ℝ) (z : Q) (f : R) (x : K) :
    (coords t).carry (J_pos t) (clockStep (Volume.ofConfig z) f x) =
      clockStep (Volume.ofConfig (config t z)) ((coords t).lapse f)
        ((coords t).carry (J_pos t) x) := by
  rw [config_volume]
  exact (coords t).carry_all (J_pos t) (σ_pos t) _ _ _

theorem no_fixed_sector (ρ : Volume) {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ U : K ≃ₗᵢ[ℂ] K,
      ∀ f x, U (clockStep ρ f x) = clockStep ρ ((coords t).lapse f) (U x) :=
  fun h => moved ρ ht (((coords t).transport ρ ρ).mp h)

#print axioms config
#print axioms density
#print axioms density_val
#print axioms density_zero
#print axioms density_add
#print axioms density_ne
#print axioms density_injective
#print axioms config_q
#print axioms config_phi
#print axioms config_zero
#print axioms config_add
#print axioms config_volume
#print axioms config_injective
#print axioms metric_transport
#print axioms no_fixed_sector

end ADM.Split.Finite.GNS.Boost
