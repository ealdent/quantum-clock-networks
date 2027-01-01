import LapseOneSpectral
import LapseOneRapid

/-! # No smooth window can carry persistent positive quadratic contact -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
open Torus TorusSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {a d : Ω → ℝ} {l p : R} {c : ℝ}

open Quantum.JetWard.Regulated (Jets jet)
open Quantum.Motion (L L_mono L_sq L_one L_smul)
variable {A : Ω → R →ₗ[ℝ] ℝ}
open Quantum.LocalHessian (Lattice)
variable {e : R} {k : Lattice} {m : ℕ} {D G : ℕ → Ω → ℝ}
/-- Smoothness required only through one window. No joint measurability
of the representing smooth fields or their derivatives enters here. -/
def SmoothAt (A : R →ₗ[ℝ] ℝ) (e : R) := ∃ u : R, ∀ r, A (r*e) = avg (u*r)

theorem Spectral.rough (w : Spectral A s l m) (hk : k ≠ 0) (he : ∀ x, |eval x e| ≤ 1)
    (f : Family s l (C e k) (fun n z => A z (C e k n)) D c)
    (g : Family s l (S e k) (fun n z => A z (S e k n)) G c) :
    ∀ᵐ z ∂μ, SmoothAt (A z) e →
      ∀ ε : ℝ, 0 < ε → ¬ ∀ n, ε ≤ c * D n z + c * G n z := by
  filter_upwards [w.ray he f g] with z hz
  rintro ⟨u,hu⟩ ε hε hp
  obtain ⟨hc,hs⟩ := rapid_pair hk u
  obtain ⟨n,hn,h₁,h₂⟩ := ((hz ε hε).and ((hc (m+2)).and (hs (m+2)))).exists
  have h := hn (hp n)
  simp only [C,S,hu] at h
  exact h.elim (not_lt.mpr h₁) (not_lt.mpr h₂)
#print axioms Spectral.rough

end ADM.LapseShell.One
