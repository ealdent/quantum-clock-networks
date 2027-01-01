import GraphCurvatureModes
import GraphKinematicsAngles

/-! # A nonzero lapse product is detected on a metric mark

A color may point entirely in a spectator direction. At each point it
suffices for one color to have nonzero metric projection.
-/
noncomputable section
namespace ADM.GraphKinematics.Curvature
open Filter MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

variable {X C : Type} [TopologicalSpace X] {N M : X → ℂ} {κ : ℂ}

/-- Physical locations, color derivatives, and the common nonzero
Jacobian and Fourier factors. The scale includes the size of a mark. -/
structure Marks (X C : Type) where
  point : ℕ → X
  color : ℕ → C
  T : C → X → Matrix
  frame : ℕ → Frame
  scale : ℕ → Axis → ℂ
  phase : Axis → ℕ → ℂ

namespace Marks
variable (v : Marks X C)

def amplitude (i : ℕ) := v.T (v.color i) (v.point i)

def value (k : Axis) (p : Probe) (i : ℕ) :=
  v.scale i k * read p (v.amplitude i)

def response (κ : ℂ) (N M : X → ℂ) (k : Axis) (p : Probe) (i : ℕ) :=
  v.scale i k * (-κ * (N (v.point i) * M (v.point i))) *
    read p (principal (v.frame i) (v.amplitude i) (dyad k))

structure Visible : Prop where
  dense : ∀ c, Dense (v.point '' {i | v.color i = c})
  continuous : ∀ c, Continuous (v.T c)
  rank : ∀ t, ∃ c, v.T c t ≠ 0
  scale : ∀ i k, v.scale i k ≠ 0

theorem separate (hv : v.Visible) (hκ : κ ≠ 0) (hN : Continuous N) (hM : Continuous M)
    (h : ∀ k p i, v.value k p i * v.response κ N M k p i = 0) :
    ∀ t, N t * M t = 0 := by
  have h₀ (i : ℕ) : v.amplitude i = 0 ∨ N (v.point i) * M (v.point i) = 0 := by
    have hh := inject (v.frame i) (v.amplitude i) (v.scale i)
      (-κ * (N (v.point i) * M (v.point i))) (hv.scale i) (fun k p => h k p i)
    exact hh.imp_right fun he => (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hκ)
  intro t
  obtain ⟨c,hc⟩ := hv.rank t
  have hh : IsClosed {x | v.T c x = 0 ∨ N x * M x = 0} :=
    (isClosed_eq (hv.continuous c) continuous_const).union
      (isClosed_eq (hN.mul hM) continuous_const)
  have hm : v.point '' {i | v.color i = c} ⊆ {x | v.T c x = 0 ∨ N x * M x = 0} := by
    rintro _ ⟨i,hi,rfl⟩
    change v.color i = c at hi
    rw [←hi]
    exact h₀ i
  exact Or.resolve_left (closure_minimal hm hh (hv.dense c t)) hc

end Marks

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {q : Tensor D} {W : s.Potential} {H : s.Operator} {x : Lp ℂ 2 μ}

/-- The analytic input consists of ordinary unshifted ray asymptotics
for a single variation on the position algebra. -/
structure Survey (s : Positions D (Lp ℂ 2 μ)) (d : D → Lp ℂ 2 μ)
    (C : Type) (κ : ℂ) (N M : X → ℂ) where
  coupling : κ ≠ 0
  left : Continuous N
  right : Continuous M
  sector : Mode.Sector s d
  marks : Ω → Marks X C
  visible : ∀ᵐ ω ∂μ, (marks ω).Visible
  rays : ∀ k p, Rays sector (fun ω => (marks ω).phase k)
    (fun ω => (marks ω).value k p) (fun ω => (marks ω).response κ N M k p)

theorem Survey.necessary [IsProbabilityMeasure μ] (w : Survey s d C κ N M)
    (v : s.Variation q W x d) (h : s.Develops q W H) (hx : s.Accepts H x) :
    ∀ t, N t * M t = 0 := by
  have ht (k : Axis) (p : Probe) : ∀ᵐ ω ∂μ, ∀ i,
      (w.marks ω).value k p i * (w.marks ω).response κ N M k p i = 0 :=
    Mode.detect (w.rays k p).carrier v h hx
  have ha := ae_all_iff.mpr fun k => ae_all_iff.mpr (ht k)
  obtain ⟨ω,hv,hh⟩ := (w.visible.and ha).exists
  exact (w.marks ω).separate hv w.coupling w.left w.right hh

#print axioms Marks.separate
#print axioms Survey.necessary
end ADM.GraphKinematics.Curvature
