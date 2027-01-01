import TorusConeUpperTail

/-! # Sharp energy threshold for the pure three-wave vacuum functional -/
noncomputable section
namespace ADM.Quantum.TorusCone
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusQuantum (Occ wave wave_card pure_wave global_sector model momentum momentum_zero Width)
open TorusForm (Block neutral_mem energy energy_ge column power power_pos mass)
variable {S : Finset Site} {c r L : ℝ} {J : ℕ}

open TorusForm (sq read)
open ScaleTT (Frame)

/-- The frames and the five-mode width may change with the spatial cutoff.
The wave widths match the epoch on each cutoff and the unit stays fixed. -/
theorem sharp_family (r d : ℝ) (hd : 0 < d) (b : Finset Site → Frame)
    (hb : ∀ S, (b S).unit = d) (hw : ∀ S, Matched (b S) r S)
    (ρ : Finset Site → Width) (hc : c ≠ 0) (p : ℝ) :
    (∃ C : ℝ, ∀ (S : Finset Site) (J : ℕ) (x : Block S J → ℂ),
      (∀ μ, x μ ≠ 0 → Pure μ.val) →
      ‖read (column (b S) (ρ S) hc r) x‖ ≤ C * Real.sqrt (sq (power p) x)) ↔ 7 < p := by
  constructor
  · rintro ⟨C,h⟩
    by_contra! hp
    obtain ⟨S,hS⟩ := seventh_unbounded r d hd C
    obtain ⟨x,hx,ha,hr⟩ := hS (Finset.Subset.refl S) le_rfl (b S) (hb S) (hw S) (ρ S) hc p hp
    have he := h S 3 x ha
    rw [hx,Real.sqrt_one,mul_one] at he
    exact hr.not_ge ((Complex.re_le_norm _).trans he)
  · intro hp
    obtain ⟨C,_,h⟩ := Upper.bounded r d hd hp
    exact ⟨C,fun S _ => h (b S) (hb S) (hw S) (ρ S) hc⟩

/-- Exact threshold for the fixed instantaneous wave frame. The exponent
is that of the weight in the squared norm. -/
theorem sharp (r d : ℝ) (hd : 0 < d) (ρ : Width) (hc : c ≠ 0) (p : ℝ) :
    (∃ C : ℝ, ∀ (S : Finset Site) (J : ℕ) (x : Block S J → ℂ),
      (∀ μ, x μ ≠ 0 → Pure μ.val) →
      ‖read (column (Frame.instant r d hd) ρ hc r) x‖ ≤ C * Real.sqrt (sq (power p) x)) ↔
      7 < p :=
  sharp_family r d hd (fun _ => Frame.instant r d hd) (fun _ => rfl)
    (fun _ => matched_instant r d hd) (fun _ => ρ) hc p

/-- The same exponent is exact for the partial sums of squared weighted
matrix entries, with no condition on repetitions of a wave site. -/
theorem sharp_mass (r d : ℝ) (hd : 0 < d) (ρ : Width) (hc : c ≠ 0) (p : ℝ) :
    (∃ C : ℝ, ∀ (S : Finset Site) (J : ℕ) (A : Finset (Block S J)),
      (∀ μ ∈ A, Pure μ.val) →
      mass (power p) (column (Frame.instant r d hd) ρ hc r) A ≤ C) ↔ 7 < p := by
  constructor
  · rintro ⟨C,h⟩
    by_contra! hp
    obtain ⟨ε,he,hcone⟩ := cone_exists
    have hD := perBand_pos he r d hd
    obtain ⟨K,hK⟩ := exists_nat_gt (C / perBand ε r d)
    let S := cutoff he hcone K
    obtain ⟨A,hA,ha⟩ := dyadic_mass he hcone (Finset.Subset.refl S) le_rfl
      (Frame.instant r d hd) ρ hc (matched_instant r d hd) hp
    exact ((div_lt_iff₀ hD).mp hK).not_ge (ha.trans (h S 3 A fun μ hm => (hA μ hm).1))
  · intro hp
    obtain ⟨C,_,h⟩ := Upper.uniform_mass r d hd hp
    exact ⟨C,fun _ _ => h _ rfl (matched_instant r d hd) ρ hc⟩

#print axioms sharp_family
#print axioms sharp
#print axioms sharp_mass

end ADM.Quantum.TorusCone
