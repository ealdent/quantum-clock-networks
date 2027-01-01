import LapseDressMetric
import LapseOneNormal

/-! # One lapse with arbitrary smooth positive kinetic multiplier -/
noncomputable section
namespace ADM.LapseShell.Dressing
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Wheeler MovingGauge.Horizontal.Kinetic.Bounded

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {T : Ω → R} {l m : R} (P : Patch l m)

open Dual.Split
open One
open LocalHessian (Lattice)
variable {e : R} {r : ℝ} {k : Lattice} {q : Cap.Ensemble Ω}

def charge (x : Torus.State μ F) (T : Ω → R) (l : R) (κ : ℝ) (p : R) (z : Ω) :=
  (3/4)*κ * mass x T (l*p*p) z

/-- A table on powers for each unit reading. Only the first two rows are
required to be represented by Hilbert vectors. -/
def Tables (u : Study R (Torus.State μ F)) (d : Cap.Density Ω)
    (T : Ω → R) (l : R) (κ : ℝ) := ∀ p, (∀ y, |eval y p| ≤ 1) →
    Integrable (charge u.ψ.val T l κ p) μ ∧ Nonempty (One.Form u l p
      (fun z => One.field d z p) (charge u.ψ.val T l κ p))

omit [InnerProductSpace ℂ F] in
theorem turn (x : Torus.State μ F) (hk : κ ≠ 0) (p : R) (z : Ω) :
    One.orient κ r * charge x T l κ p z = r * avg (l*p*p*T z) * ρ x z := by
  rw [One.orient,charge,mass,← mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hk),mul_assoc r]

theorem family (ht : Tables u d T l κ) (hk : κ ≠ 0)
    (hp : ∀ z y, 0 < eval y (T z)) (he : One.Window l e r) {P : ℕ → R} (hf : One.Small P) :
    One.Family u l (fun n => P n*e) (fun n z => One.field d z (P n*e))
      (fun n => charge u.ψ.val T l κ (P n*e)) (One.orient κ r) := by
  have hu := One.window_small hf he.small
  refine ⟨fun n => One.field_variable d (hu n),fun n => (ht _ (hu n)).1,
    fun n z => ?_,fun n => (ht _ (hu n)).2⟩
  rw [turn _ hk]
  refine mul_nonneg ?_ (sq_nonneg _)
  rw [← smul_eq_mul,← map_smul,← Cap.sample_avg]
  apply integral_nonneg
  intro y
  rw [Cap.sample,map_smul,smul_eq_mul,map_mul,← mul_assoc]
  exact mul_nonneg (he.product _ _) (hp _ _).le

omit [InnerProductSpace ℂ F] in
theorem two (x : Torus.State μ F) (hk : κ ≠ 0) (n : ℕ) (z : Ω) :
    One.orient κ r * charge x T l κ (One.C e k n) z +
    One.orient κ r * charge x T l κ (One.S e k n) z =
      r * avg (l*e*e*T z) * ρ x z := by
  have he : l*One.C e k n*One.C e k n + l*One.S e k n*One.S e k n = l*e*e := by
    unfold One.C One.S
    calc
      _ = l*e*e*(cosRay k n*cosRay k n + sinRay k n*sinRay k n) := by ring
      _ = _ := by rw [One.circle,mul_one]
  rw [turn _ hk,turn _ hk,← add_mul,← mul_add,← map_add,← add_mul,he]

#print axioms turn
#print axioms family
#print axioms two

end ADM.LapseShell.Dressing
