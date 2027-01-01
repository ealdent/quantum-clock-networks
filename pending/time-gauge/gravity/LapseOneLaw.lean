import LapseOnePair

/-! # One normal forces roughness at each occupied volume window -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory Torus TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3600
open Cap (Density smear cap charge sample ν Cell)
open LocalHessian (Lattice)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {d : Density Ω} {l p e : R} {κ r : ℝ} {k : Lattice}
/-- Positive volume in the spatial window forces pointwise Fourier
lower bounds under the state. Smooth-test order is independent of all
of the choices inside the quantifier. -/
def Floor (s : Study R (Torus.State μ F)) (d : Density Ω) (l : R) (m : ℕ) :=
  ∀ {e r k κ}, Window l e r → κ ≠ 0 → Pair s d l κ e k →
    ∀ᵐ z ∂μ, s.ψ.val z ≠ 0 → (¬ ∀ᵐ x ∂ν, sample e x ≠ 0 → d.v z x = 0) →
      ∀ᶠ n : ℕ in atTop, 1/2 < |((n:ℝ)+1)^(m+2) * field d z (C e k n)| ∨
        1/2 < |((n:ℝ)+1)^(m+2) * field d z (S e k n)|

theorem Normal.floor [CompleteSpace F] (h : Normal s d l) : ∃ m, Floor s d l m := by
  obtain ⟨m,w⟩ := spectral h.readout h.symm
  refine ⟨m,?_⟩
  intro e r k κ he hκ ht
  have hc := he.family (cosRay_le k) hκ ht.1
  have hs := he.family (sinRay_le k) hκ ht.2
  filter_upwards [w.ray he.small hc hs] with z hz
  intro hx hv
  have hρ : 0 < ρ s.ψ.val z := sq_pos_of_pos (norm_pos_iff.mpr hx)
  filter_upwards [hz _ (mul_pos ((he.exposed_pos d z).mpr hv) hρ)] with n hn
  exact hn (both _ _ _ _ hκ _ _ _ n).ge

theorem Normal.no_smooth [CompleteSpace F] (h : Normal s d l)
    (he : Window l e r) (hk : k ≠ 0) (hκ : κ ≠ 0) (ht : Pair s d l κ e k) :
    ∀ᵐ z ∂μ, s.ψ.val z ≠ 0 → SmoothAt (field d z) e →
      ∀ᵐ x ∂ν, sample e x ≠ 0 → d.v z x = 0 := by
  obtain ⟨m,hf⟩ := h.floor
  filter_upwards [hf he hκ ht] with z hz
  rintro hx ⟨u,hu⟩
  by_contra hv
  obtain ⟨hc,hs⟩ := rapid_pair hk u
  obtain ⟨n,hn,h₁,h₂⟩ := ((hz hx hv).and ((hc (m+2)).and (hs (m+2)))).exists
  simp only [C,S,hu] at hn
  exact hn.elim (not_lt.mpr h₁) (not_lt.mpr h₂)
#print axioms Normal.floor
#print axioms Normal.no_smooth

end ADM.LapseShell.One
