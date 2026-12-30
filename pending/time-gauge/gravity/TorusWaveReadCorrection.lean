import TorusWaveReadClean

/-! # Passing to an exactly orthogonal pair of finite neutral packets -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable {α β : Labels} {p q : ℝ → ↥neutral} {R : Finset AllMode} {C : ℝ}

structure Arm (α : Labels) (R : Finset AllMode) (C : ℝ) (p : ℝ → ↥neutral) : Prop where
  localizes : Localized α p
  noVac : ∀ h > 0, ⟪vacuum,p h⟫_ℂ = 0
  finite : ∀ᶠ h in 𝓝[>] 0, Clean R h C (p h)

structure Arms (α β : Labels) (R : Finset AllMode) (C : ℝ) (p q : ℝ → ↥neutral) : Prop where
  left : Localized α p
  right : Localized β q
  orth : ∀ h > 0, ⟪p h,q h⟫_ℂ = 0
  finite : ∀ᶠ h in 𝓝[>] 0, Clean R h C (p h) ∧ Clean R h C (q h)

theorem correction (hp : Arm α R C p) (hq : Arm β R C q)
    (ht : Tendsto (fun h => ‖⟪p h,q h⟫_ℂ‖) (𝓝[>] 0) (𝓝 0)) :
    Arms α β R C p (fun h => corrected (p h) (q h)) := by
  have hc : Tendsto (fun h => ‖remove (p h) (q h) - q h‖) (𝓝[>] 0) (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [remove,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,hp.localizes.unit _ hh,mul_one]
  have hh' : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < ‖remove (p h) (q h)‖ := by
    filter_upwards [self_mem_nhdsWithin,hc.eventually (gt_mem_nhds zero_lt_one)] with h hh hd
    by_contra! hv
    rw [norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)),zero_sub,norm_neg,hq.localizes.unit _ hh] at hd
    exact (lt_irrefl _) hd
  refine ⟨hp.localizes,Capped.localized_of_close hq.localizes
    (fun h _ => corrected_unit _ _) ?_,fun h hh => corrected_zero (hp.localizes.unit _ hh)
    (hp.noVac _ hh) _,?_⟩
  · have hd := hc.const_mul 2
    rw [mul_zero] at hd
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hd
    filter_upwards [self_mem_nhdsWithin,hh'] with h hh hv
    rw [corrected,if_pos hv]
    exact Capped.normalize_distance hv (hq.localizes.unit _ hh)
  · filter_upwards [hp.finite,hq.finite,hh'] with h hx hy hv
    rw [corrected,if_pos hv]
    exact ⟨hx,hx.remove hy⟩

#print axioms correction

end ADM.Quantum.TorusAtlas.Clip.WaveRead
