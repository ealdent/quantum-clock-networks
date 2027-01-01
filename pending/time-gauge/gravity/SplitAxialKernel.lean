import SplitAxialKernelPeriod

/-! # Radical of the longitudinal block of the finite spatial constraint bracket -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Dispersion (Axial)
open NodeShift (spatial)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R} {c : ℝ}

open AxialData (Longitudinal)

/-- The tests may be restricted to smooth functions of the longitudinal
coordinate alone. Their samples still cover every axial lattice profile. -/
theorem radical_test (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c)
    (hc : c ≠ 0) (hu : Axial (sample n u)) :
    (∀ v : R, Longitudinal v →
      poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n) z = 0) ↔
      skewEight (sample n u) = 0 := by
  constructor
  · intro h
    have hv : Longitudinal (AxialData.extend (skewEight (sample n u))) :=
      AxialData.cylinder_longitudinal _
    have he := h _ hv
    rw [bracket_pairing hz hp hu (hv.grid n),
      AxialData.sample_extend (skewEight_axial hu), mul_eq_zero,
      or_iff_right (mul_ne_zero two_ne_zero hc), mean_self_zero, skewEight_diff_zero] at he
    exact he
  · intro h v hv
    rw [bracket_pairing hz hp hu (hv.grid n), h, map_zero, mul_zero, map_zero, mul_zero]

/-- On any finite grid the radical consists precisely of sampled profiles
invariant under translation by sixteen cells. -/
theorem radical_period (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c)
    (hc : c ≠ 0) (hu : Axial (sample n u)) :
    (∀ v : R, Axial (sample n v) →
      poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n) z = 0) ↔
      Function.Periodic (sample n u) ((16 : ℕ) • axisUnit n) := by
  rw [← skewEight_zero_iff]
  constructor
  · exact fun h => (radical_test hz hp hc hu).mp fun v hv => h v (hv.grid n)
  · intro h v hv
    rw [bracket_pairing hz hp hu hv, h, map_zero, mul_zero, map_zero, mul_zero]

/-- On odd grids the only null longitudinal profiles are constants at the nodes. -/
theorem radical (hN : Odd (n+1)) (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c)
    (hc : c ≠ 0) (hu : Axial (sample n u)) :
    (∀ v : R, Axial (sample n v) →
      poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n) z = 0) ↔
      ∀ x y, sample n u x = sample n u y :=
  (radical_period hz hp hc hu).trans
    ((skewEight_zero_iff _).symm.trans (skewEight_constant_iff hN hu))

theorem radical_longitudinal (hN : Odd (n+1)) (hz : AxialData.Flat z)
    (hp : ∀ x, momentumAt z x 0 0 = c) (hc : c ≠ 0) (hu : Axial (sample n u)) :
    (∀ v : R, Longitudinal v →
      poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n) z = 0) ↔
      ∀ x y, sample n u x = sample n u y :=
  (radical_test hz hp hc hu).trans (skewEight_constant_iff hN hu)

theorem radical_data (hN : Odd (n+1)) {p t : ℝ} (hp : p ≠ 0) (ht : t ≠ 0)
    (a b : Cell n → ℝ) (hu : Axial (sample n u)) :
    (∀ v : R, Axial (sample n v) →
      poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n)
        (AxialData.data p a b t) = 0) ↔
      ∀ x y, sample n u x = sample n u y := by
  apply radical hN (AxialData.flat_data _ _ _ _) _ (mul_ne_zero ht hp) hu
  intro x
  rw [AxialData.momentumAt_data]
  rfl

/-- The classification applies on the simultaneous constraint surface for
both normals and every nodal shift, at each cutoff in the odd grid sequence. -/
theorem shell_radical (j : ℕ) {p t : ℝ} (hp : p ≠ 0) (ht : t ≠ 0)
    {a b : Cell (W.index j) → ℝ} (ha : Axial a) (hb : Axial b)
    (hu : Axial (sample (W.index j) u)) :
    AxialData.OnGrid (AxialData.data p a b t) ∧
    ((∀ v : R, Axial (sample (W.index j) v) →
      poisson ((spatial (long u)).grid (W.index j)) ((spatial (long v)).grid (W.index j))
        (AxialData.data p a b t) = 0) ↔
      ∀ x y, sample (W.index j) u x = sample (W.index j) u y) :=
  ⟨AxialData.onGrid hp ha hb t,
    radical_data (show Odd (W.index j + 1) from ⟨j+10, rfl⟩) hp ht a b hu⟩

#print axioms radical_test
#print axioms radical_period
#print axioms radical
#print axioms radical_longitudinal
#print axioms radical_data
#print axioms shell_radical

end ADM.Split.AxialLie
