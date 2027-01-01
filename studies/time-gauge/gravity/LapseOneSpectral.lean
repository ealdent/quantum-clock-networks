import LapseOneResponse

/-! # An almost sure lower bound on occupied mode pairs from a single symmetric normal -/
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
/-- All windows, directions and charges share one order. The rate at
which the alternative sets in may depend on the sample and the test. -/
def Spectral (A : Ω → R →ₗ[ℝ] ℝ) (s : Study R (Torus.State μ F)) (l : R) (m : ℕ) :=
  ∀ (P Q : ℕ → R) (D G : ℕ → Ω → ℝ) (c : ℝ),
    Family s l P (fun n z => A z (P n)) D c →
    Family s l Q (fun n z => A z (Q n)) G c →
    JetGrowth P m → JetGrowth Q m → Small P → Small Q →
    ∀ᵐ z ∂μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ε ≤ c * D n z + c * G n z →
        1/2 < |((n:ℝ)+1)^(m+2) * A z (P n)| ∨
        1/2 < |((n:ℝ)+1)^(m+2) * A z (Q n)|

theorem spectral [CompleteSpace F] (h : Readout s A) (hs : Sym s l) :
    ∃ m, Spectral A s l m := by
  obtain ⟨m,hm⟩ := order h hs
  refine ⟨m,fun _ _ _ _ _ f g hp hq ep eq => ?_⟩
  exact floor_ae (f.compressed h) (g.compressed h)
    (velocity_growth h.compressed hm hp ep) (velocity_growth h.compressed hm hq eq)

def C (e : R) (k : Lattice) (n : ℕ) := cosRay k n * e
def S (e : R) (k : Lattice) (n : ℕ) := sinRay k n * e

theorem Spectral.ray (w : Spectral A s l m) (he : ∀ x, |eval x e| ≤ 1)
    (f : Family s l (C e k) (fun n z => A z (C e k n)) D c)
    (g : Family s l (S e k) (fun n z => A z (S e k n)) G c) :
    ∀ᵐ z ∂μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ε ≤ c * D n z + c * G n z →
        1/2 < |((n:ℝ)+1)^(m+2) * A z (C e k n)| ∨
        1/2 < |((n:ℝ)+1)^(m+2) * A z (S e k n)| :=
  w _ _ _ _ _ f g ((jet_pair k m).1.window e) ((jet_pair k m).2.window e)
    (window_small (cosRay_le k) he) (window_small (sinRay_le k) he)
#print axioms spectral
#print axioms Spectral.ray

end ADM.LapseShell.One
