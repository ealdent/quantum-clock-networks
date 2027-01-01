import LapseOneSource

/-! # Pairing two quadratures removes every oscillatory term from the contact -/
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
/-- First-row assumptions for the single fixed lapse. There is no
regularity or linearity condition on the map from lapses to operators. -/
structure Normal (s : Study R (Torus.State μ F)) (d : Density Ω) (l : R) : Prop where
  action : ∀ p x, ∀ᵐ z ∂μ, (s.F p x) z = (field d z p : ℂ) • x z
  symm : Sym s l

theorem Normal.readout (h : Normal s d l) : Readout s (field d) :=
  ⟨h.action,fun z p => Cap.smear_cs (cap d z) p⟩

def Tests (s : Study R (Torus.State μ F)) (d : Density Ω) (l : R)
    (κ : ℝ) (P : ℕ → R) :=
  ∀ n, Nonempty (Form s l (P n) (fun z => field d z (P n)) (contact d s.ψ.val l κ (P n)))

/-- A ray pair needs the double commutator on the powers of just
these two countable sequences of readings. -/
def Pair (s : Study R (Torus.State μ F)) (d : Density Ω) (l : R)
    (κ : ℝ) (e : R) (k : Lattice) :=
  Tests s d l κ (C e k) ∧ Tests s d l κ (S e k)

theorem Window.family (h : Window l e r) {P : ℕ → R} (hP : Small P)
    (hκ : κ ≠ 0) (ht : Tests s d l κ (fun n => P n*e)) :
    Family s l (fun n => P n*e) (fun n z => field d z (P n*e))
      (fun n => contact d s.ψ.val l κ (P n*e)) (orient κ r) := by
  refine ⟨fun n => field_variable d (window_small hP h.small n),
    fun n => contact_int _ _ _ _ _,fun n z => ?_,ht⟩
  rw [oriented d _ l hκ]
  exact mul_nonneg (h.charge d z _) (sq_nonneg _)

omit [InnerProductSpace ℂ F] in
theorem both (d : Density Ω) (x : Torus.State μ F) (l e : R) (hκ : κ ≠ 0)
    (k : Lattice) (z : Ω) (r : ℝ) (n : ℕ) :
    orient κ r * contact d x l κ (C e k n) z + orient κ r * contact d x l κ (S e k n) z =
      exposed d l e r z * ρ x z := by
  have he : l*C e k n*C e k n + l*S e k n*S e k n = l*e*e := by
    unfold C S
    calc
      _ = l*e*e*(cosRay k n*cosRay k n + sinRay k n*sinRay k n) := by ring
      _ = _ := by rw [circle,mul_one]
  rw [oriented d _ _ hκ,oriented d _ _ hκ,← add_mul,← mul_add,← map_add,he,exposed]
#print axioms Normal.readout
#print axioms Window.family
#print axioms both

end ADM.LapseShell.One
