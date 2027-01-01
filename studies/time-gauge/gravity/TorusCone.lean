import TorusConeDyadic

/-! # Critical angular obstruction on the pure wave vacuum column -/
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

open TorusForm (H_hermitian vac sq read expectation intensity after_diagonal power_vac)

/-- A diagonal offset may be chosen independently for each finite block,
including nonlinear dependence on all occupation intensities. -/
theorem form_unbounded (r unit : ℝ) (hu : 0 < unit) (B : ℝ) :
    ∃ S₀ : Finset Site, ∀ {S : Finset Site}, S₀ ⊆ S → ∀ {J : ℕ}, 3 ≤ J →
      ∀ (b : ScaleTT.Frame), b.unit = unit → Matched b r S →
      ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0) (p : ℝ), p ≤ 7 →
      ∀ offset : (Block S J → ℝ) → ℝ, ∃ y : Block S J → ℂ, sq (power p) y = 1 ∧
        B < |expectation (TorusForm.H b ρ hc r S J) y - offset (intensity y)| := by
  obtain ⟨S₀,h⟩ := seventh_unbounded r unit hu B
  refine ⟨S₀,?_⟩
  intro S hs J hJ b hunit hw ρ c hc p hp offset
  obtain ⟨x,hx,ha,hr⟩ := h hs hJ b hunit hw ρ hc p hp
  have hv : x (vac S J) = 0 := by
    by_contra he
    have hcard := (ha _ he).card
    change (0 : Occ S).card = 3 at hcard
    simp at hcard
  exact after_diagonal (TorusForm.H b ρ hc r S J) (H_hermitian b ρ hc r) (power_vac p) hv hx hr offset

/-- Already at particle ceiling three and the exact instantaneous frame. -/
theorem no_relative_form_bound (r unit : ℝ) (hu : 0 < unit) (ρ : Width) (hc : c ≠ 0)
    (p : ℝ) (hp : p ≤ 7) (offset : ∀ S : Finset Site, (Block S 3 → ℝ) → ℝ) :
    ¬ ∃ K : ℝ, ∀ (S : Finset Site) (y : Block S 3 → ℂ),
      |expectation (TorusForm.H (ScaleTT.Frame.instant r unit hu) ρ hc r S 3) y - offset S (intensity y)| ≤
        K * sq (power p) y := by
  rintro ⟨K,hK⟩
  obtain ⟨S,h⟩ := form_unbounded r unit hu K
  obtain ⟨y,hy,he⟩ := h (Finset.Subset.refl S) le_rfl _ rfl (matched_instant r unit hu)
    ρ hc p hp (offset _)
  have hh := hK S y
  rw [hy,mul_one] at hh
  exact he.not_ge hh

/-- A convenient necessity statement for the critical power. -/
theorem necessary (r unit : ℝ) (hu : 0 < unit) (ρ : Width) (hc : c ≠ 0)
    (p C : ℝ) (h : ∀ S : Finset Site, ∀ x : Block S 3 → ℂ, sq (power p) x = 1 →
      (∀ i, x i ≠ 0 → Pure i.val) →
      ‖read (column (ScaleTT.Frame.instant r unit hu) ρ hc r) x‖ ≤ C) :
    7 < p := by
  by_contra! hp
  obtain ⟨S,hS⟩ := seventh_unbounded r unit hu C
  obtain ⟨x,hx,ha,hr⟩ := hS (Finset.Subset.refl S) le_rfl _ rfl (matched_instant r unit hu)
    ρ hc p hp
  exact hr.not_ge ((Complex.re_le_norm _).trans (h S x hx ha))

#print axioms form_unbounded
#print axioms no_relative_form_bound
#print axioms necessary

end ADM.Quantum.TorusCone
