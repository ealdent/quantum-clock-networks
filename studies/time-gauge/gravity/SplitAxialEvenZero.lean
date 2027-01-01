import SplitAxialKernel

/-! # When every pair in the forward longitudinal block vanishes -/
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

private theorem period_all_iff (n : ℕ) :
    (∀ u : R, Axial (sample n u) →
      Function.Periodic (sample n u) ((16 : ℕ) • axisUnit n)) ↔ n+1 ∣ 16 := by
  constructor
  · intro h
    let U : Cell n → ℝ := fun x => if x 0 = 0 then 1 else 0
    have hu : Axial U := by intro x y he; simp only [U, he]
    have hs := AxialData.sample_extend hu
    have hi := h (AxialData.extend U) (by rw [hs]; exact hu)
    rw [hs] at hi
    have he := hi 0
    have h0 : axisUnit n 0 = 1 := by
      simp [axisUnit, rot, arm, r1, Radius.fixed]
    apply (ZMod.natCast_eq_zero_iff 16 (n+1)).mp
    simpa [U, h0, nsmul_eq_mul] using he
  · intro hd u _ x
    have hz : (16 : ℕ) • axisUnit n = 0 := by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff 16 (n+1)).mpr hd, zero_mul]
      rfl
    rw [hz, add_zero]

theorem forward_zero_iff (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c) :
    (∀ u : R, Axial (sample n u) → ∀ v : R, Axial (sample n v) →
      poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n) z = 0) ↔
    c = 0 ∨ n+1 ∣ 16 := by
  by_cases hc : c = 0
  · exact iff_of_true (fun _ hu _ hv => by rw [bracket_pairing hz hp hu hv, hc, mul_zero,
      zero_mul]) (Or.inl hc)
  rw [or_iff_right hc, ← period_all_iff]
  exact forall_congr' fun _ => forall_congr' fun hu => radical_period hz hp hc hu

theorem odd_not_dvd_sixteen (hN : Odd (n+1)) (hn : 3 ≤ n+1) : ¬ n+1 ∣ 16 := by
  intro hd
  have h : Nat.Coprime (n+1) 16 := hN.coprime_two_right.pow_right 4
  have h1 := h.eq_one_of_dvd hd
  omega

#print axioms forward_zero_iff
#print axioms odd_not_dvd_sixteen

end ADM.Split.AxialLie
