import SliceWeylBareDistance
import SliceWeylNonlinear

/-! # The actual neutral lift adds exactly the reserve's particle count -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bare
open Set Filter ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.LatticeCharge (Site)
open ADM.Quantum.Osgood (siteFreq siteFreq_pos clockU atPlanck)
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.Osgood.Pair.Sample (Hilbert)
open ADM.Quantum.Osgood.Pair.Escape (few bounded project project_le project_apply
  project_inner project_idem project_mono mass_sum source source_mass sparse_test)
open ADM.Quantum.AntiWick.Infinite (AllMode AllOcc)
open ADM.Quantum.AntiWick.Infinite.Occupation (ParticleCap ModeBound TotalBound)
open scoped Topology InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
variable {x y : Hilbert} {s c a h t δ ε B M b r : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {n N L R : ℕ} {i : Site} {S : Finset Site}

open ADM.Slice.WaveSharp
variable {ξ η : Space} {p : Lift.Scheme}

theorem ambient_cap (hb : Particles.Below N (incl ξ)) :
    ParticleCap (toAmbient ξ) N := by
  intro μ hμ
  by_cases hm : μ ∈ Set.range allSlots
  · obtain ⟨ν,rfl⟩ := hm
    rw [ambient_coeff] at hμ
    have hc := le_of_not_gt (fun h => hμ (hb _ h))
    simpa only [allSlots,slots,Multiset.card_map] using hc
  exact False.elim (hμ (wavesOnly_zero (tower.symm ξ) hm))

theorem physical_cap (J : Lift.Reserve p) (R : ℕ) (hb : Particles.Below N (incl ξ)) :
    ParticleCap (J.physical R ξ).val (N + p.extra R) := by
  rw [J.physical_val]
  exact ambient_cap ((J.seat_below R ξ N).mpr hb)

theorem flow_cap (J : Lift.Reserve p) (R : ℕ) (hb : Particles.Below N (incl ξ))
    (ω : Occ → ℝ) (τ : ℝ) :
    ParticleCap (J.physical R (Lift.move ω τ ξ)).val (N + p.extra R) :=
  physical_cap J R (Lift.move_below ω τ hb)

theorem below_near (hξ : ‖ξ‖ = 1) (he : 0 < ε) :
    ∃ η : Space, ‖η‖ = 1 ∧ ‖ξ-η‖ < ε ∧ ∃ N, Particles.Below N (incl η) := by
  obtain ⟨η,⟨v,rfl⟩,ht⟩ := Metric.mem_closure_iff.mp (core_dense ξ)
    (min (ε/2) 1) (by positivity)
  rw [dist_eq_norm,lt_min_iff] at ht
  have hn : embed v ≠ 0 := by
    intro h
    have hh := ht.2
    rw [h,sub_zero,hξ] at hh
    exact (lt_irrefl _) hh
  let z := (‖embed v‖:ℂ)⁻¹
  have hp := norm_pos_iff.mpr hn
  have hu : ‖z • embed v‖ = 1 := by
    rw [norm_smul,show z = (‖embed v‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']
  have hc : (‖embed v‖:ℂ) • (z • embed v) = embed v :=
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') _
  have hd : ‖embed v - z • embed v‖ ≤ ‖ξ - embed v‖ := by
    have h : embed v - z • embed v = (((‖embed v‖-1:ℝ):ℂ)) • (z • embed v) := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,hc,one_smul]
    rw [h,norm_smul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,← hξ]
    exact abs_norm_sub_norm_le _ _
  refine ⟨z • embed v,hu,(norm_sub_le_norm_sub_add_norm_sub _ (embed v) _).trans_lt
    (by linarith only [hd,ht.1]),?_⟩
  have hmem : z • embed v ∈ core := core.smul_mem z v.property
  exact hmem

#print axioms physical_cap
#print axioms flow_cap
#print axioms below_near
end ADM.Slice.Tidal.Fock.Bare
