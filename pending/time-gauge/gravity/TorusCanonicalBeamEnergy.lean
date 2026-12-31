import TorusCanonicalBeamEnergyDomain
import TorusCanonicalDisplaced

/-! # The free radiative budget for a growing displacement -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
open Filter
open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (GroupLaw)
open ADM.Slice.WaveSharp (Momentum)
open ADM.Slice.Tidal (Slot)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Smear (Profile)
open ADM.Slice.Tidal.Scalar (omega)
open Fock (incl embed ground total flow code)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {δ : ℝ} {p : Profile δ} {b : Slot} (S : Scan p b)

theorem Scan.beam_scaled_iff {α : Type*} {l : Filter α} {h R : α → ℝ} :
    Tendsto (fun i => h i * (⟪S.beam (R i),
      GroupLaw.energy Fock.flow (S.beamVector (R i))⟫_ℂ).re) l (𝓝 0) ↔
      Tendsto (fun i => h i * (R i)^2) l (𝓝 0) := by
  simp_rw [S.beam_energy]
  let K : ℝ := (1+√2)/9
  have hk : 0 < K := by unfold K; positivity
  have heq : (fun i => h i * ((R i)^2*(1+√2)/9)) = fun i => h i * (R i)^2 * K := by
    funext i
    unfold K
    ring
  rw [heq]
  constructor
  · intro hh
    simpa only [mul_div_cancel_right₀ _ hk.ne',zero_div] using hh.div_const K
  · intro hh
    simpa only [zero_mul] using hh.mul_const K

theorem Scan.beam_scaled_strong {α : Type*} {l : Filter α} {h R : α → ℝ}
    (hh : Tendsto h l (𝓝 0)) (hr : Tendsto (fun i => h i * (R i)^2) l (𝓝 0)) :
    Tendsto (fun i => (h i:ℂ) • GroupLaw.energy Fock.flow (S.beamVector (R i))) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he := (S.beam_scaled_iff (h:=h) (R:=R)).mpr hr
  have hs := (he.pow 2).add ((hh.mul hr).div_const 3)
  simp only [zero_mul,zero_div,zero_pow (by decide : 2 ≠ 0),zero_add] at hs
  have hsq : Tendsto (fun i =>
      ‖(h i:ℂ) • GroupLaw.energy Fock.flow (S.beamVector (R i))‖^2) l (𝓝 0) := by
    refine hs.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [norm_smul,mul_pow ‖(h i:ℂ)‖,S.beam_second,S.beam_energy,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  have hw := hsq.sqrt
  rw [Real.sqrt_zero] at hw
  exact hw.congr' (Eventually.of_forall fun i => Real.sqrt_sq (norm_nonneg _))

theorem Scan.displacement_scaled_iff (count : ℝ → ℕ) :
    Tendsto (fun h => h * (⟪S.beam (Spectrum.displacement (count h)),
      GroupLaw.energy Fock.flow (S.beamVector (Spectrum.displacement (count h)))⟫_ℂ).re)
        (𝓝[>] (0:ℝ)) (𝓝 0) ↔
      Tendsto (fun h => h * ((count h:ℝ)+1)^4) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [S.beam_scaled_iff]
  simp only [Spectrum.displacement,← pow_mul,Nat.reduceMul]

/-- The free energy budget can be imposed along with any fixed-level
condition. In particular the same choice works for the one-system clock. -/
theorem displacement_schedule (P : ℝ → ℕ → Prop)
    (hp : ∀ n, ∀ᶠ h in 𝓝[>] (0:ℝ), P h n) :
    ∃ count : ℝ → ℕ, Tendsto count (𝓝[>] (0:ℝ)) atTop ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), P h (count h)) ∧
      Tendsto (fun h => h * ((count h:ℝ)+1)^4) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ha (n : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), P h n ∧ h * ((n:ℝ)+1)^4 < 1/((n:ℝ)+1) := by
    apply (hp n).and
    exact (hh.mul_const (((n:ℝ)+1)^4)).eventually (gt_mem_nhds (by rw [zero_mul]; positivity))
  obtain ⟨count,hc,hs⟩ := Pair.Sequence.diagonal _ ha
  refine ⟨count,hc,hs.mono fun _ h => h.1,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hc) ?_ (hs.mono fun _ h => h.2.le)
  filter_upwards [self_mem_nhdsWithin] with h hpos
  exact mul_nonneg (le_of_lt hpos) (by positivity)

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
variable {s c a : ℝ} {u : Atlas s c} {ρ : TorusQuantum.Width} {w : Window u a}
variable {E : Fock.Lift.Scheme} {J : Fock.Lift.Reserve E} {D : Layout J}

theorem ArrayClock.beam_schedule (L : ArrayClock p b s c a) (P : Apparatus ρ w D)
    {N : ℝ → ℕ} (hp : P.measurement.Fires p b N) :
    ∃ count : ℝ → ℕ, Tendsto count (𝓝[>] (0:ℝ)) atTop ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), L.Resolved P h (N h) (count h)) ∧
      Tendsto (fun h => h * (⟪L.scan.beam (displacement (count h)),
        GroupLaw.energy Fock.flow (L.scan.beamVector (displacement (count h)))⟫_ℂ).re)
          (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨count,hc,hr,he⟩ := displacement_schedule _ (L.resolve P hp)
  exact ⟨count,hc,hr,(L.scan.displacement_scaled_iff count).mpr he⟩

#print axioms displacement_schedule
#print axioms ArrayClock.beam_schedule
#print axioms Scan.beam_scaled_iff
#print axioms Scan.beam_scaled_strong
#print axioms Scan.displacement_scaled_iff

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
