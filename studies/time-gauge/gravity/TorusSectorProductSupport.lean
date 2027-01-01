import TorusSectorProductAlgebra

/-! # From invariant support to small projection error for every bounded continuous probe -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate Real
open Osgood (Probe)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {f : Labels → ℝ} {C B : ℝ}

namespace Leakage

def sweep (j : I) (K : Set Labels) : Set Labels :=
  (fun p : Labels × ℝ => turn (component j) p.2 p.1) '' (K ×ˢ Icc 0 (2*π))

/-- All translates used by the three circle averages, in the order in which they act. -/
def translates (K : Set Labels) := sweep 2 (sweep 1 (sweep 0 K))

theorem sweep_compact (j : I) (hk : IsCompact K) : IsCompact (sweep j K) :=
  (hk.prod isCompact_Icc).image (turn_continuous j)

theorem translates_compact (hk : IsCompact K) : IsCompact (translates K) :=
  sweep_compact _ (sweep_compact _ (sweep_compact _ hk))

theorem circle_on (j : I) (hb : ∀ z ∈ sweep j K, |f z| ≤ B) :
    ∀ z ∈ K, |circle j f z| ≤ B := by
  intro z hz
  have ht : 0 < 2*π := Real.two_pi_pos
  rw [circle,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_comm (2 * π) B,
    ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
    (f:=fun t => f (turn (component j) t z)) (C:=B) (fun t htm => by
      rw [uIoc_of_le ht.le] at htm
      rw [Real.norm_eq_abs]
      exact hb _ ⟨(z,t),⟨hz,Ioc_subset_Icc_self htm⟩,rfl⟩)
  rwa [sub_zero,abs_of_pos ht] at h

theorem orbit_on (hb : ∀ z ∈ translates K, |f z| ≤ B) :
    ∀ z ∈ K, |orbit f z| ≤ B :=
  circle_on 0 (circle_on 1 (circle_on 2 hb))

end Leakage

open Leakage (translates)

/-- Control a noninvariant integrand by averaging it before using support. -/
theorem Supported.raw_upper (hp : Supported K ψ) (hc : Continuous f)
    (hg : ∀ z, |f z| ≤ C) (hb : ∀ z ∈ translates K, |f z| ≤ B)
    {r : ℝ} (hr : B < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), husimi (ψ h) h f < r := by
  let A : Test := ⟨orbit f,orbit_continuous hc,⟨C,orbit_bound hg⟩,orbit_invariant hc⟩
  have hu : ∀ z ∈ K, A.f z ≤ B :=
    fun z hz => (le_abs_self _).trans (Leakage.orbit_on hb z hz)
  filter_upwards [hp.upper A B hu r hr] with h hh
  rwa [← husimi_orbit (ψ h) h hc hg]

/-- Uniform approximation on the translates controls the L² distance of multipliers
on the given states, with no bound on the error required away from the compact set
beyond the two probes' individual global bounds. -/
theorem Supported.mult_near (hp : Supported K ψ) {P Q : Probe AllMode}
    (hc : Continuous P.value) (hd : Continuous Q.value) {ε η : ℝ} (he : 0 ≤ ε) (het : ε < η)
    (hb : ∀ z ∈ translates K, |P.value z - Q.value z| ≤ ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      ‖(P.dilate √h).env.mult (ψ h).val - (Q.dilate √h).env.mult (ψ h).val‖ < η := by
  let g : Labels → ℝ := fun z => |P.value z - Q.value z|^2
  have hg : Continuous g := (hc.sub hd).abs.pow 2
  have hC : ∀ z, |g z| ≤ (P.cap+Q.cap)^2 := fun z =>
    (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (P.bounded z) (Q.bounded z))) 2)
  have hB : ∀ z ∈ translates K, |g z| ≤ ε^2 := fun z hz =>
    (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hb z hz) 2)
  have hsq : ε^2 < η^2 := by nlinarith
  filter_upwards [hp.raw_upper hg hC hB hsq] with h hh
  apply lt_of_pow_lt_pow_left₀ 2 (he.trans het.le)
  rw [Leakage.distance_sq]
  exact hh

/-- Strong vanishing of the full Fock projection error. The probe itself need not be
translation invariant, cylindrical, or uniformly continuous on all labels. -/
theorem Supported.residual (hp : Supported K ψ) (hk : IsCompact K)
    (P : Probe AllMode) (hc : Continuous P.value) :
    Tendsto (fun h => ‖(P.dilate √h).residual (ψ h).val‖) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ht => Eventually.of_forall fun _ =>
    ht.trans_le (norm_nonneg _),fun ε he => ?_⟩
  obtain ⟨Q,hd,⟨A,_,hA⟩,hb⟩ :=
    Leakage.approximate (Leakage.translates_compact hk) hc (half_pos (half_pos he))
  have ht : Tendsto (fun h : ℝ => √h * A) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_mul] using
      ((Real.continuous_sqrt.mul (continuous_const (y:=A))).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
  have hh := hp.mult_near hc hd (half_pos (half_pos he)).le (half_lt_self (half_pos he))
    (fun z hz => (hb z hz).le)
  filter_upwards [self_mem_nhdsWithin,hh,ht.eventually (gt_mem_nhds (half_pos he))]
    with h hpos hn ht'
  have hq := hA √h (Real.sqrt_nonneg _) (ψ h).val
  rw [Submodule.norm_coe,hp.unit h hpos,mul_one] at hq
  exact (Leakage.compare _ (Q.dilate √h) _).trans_lt
    ((add_lt_add hn (hq.trans_lt ht')).trans_eq (add_halves ε))

#print axioms Leakage.translates_compact
#print axioms Supported.raw_upper
#print axioms Supported.mult_near
#print axioms Supported.residual

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
