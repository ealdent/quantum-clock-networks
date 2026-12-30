import HJMovingLimit

/-! # Local flat Hessians on the actual configuration space

Each row is a finite sum of coordinate derivatives, with smooth coefficients
fixed at the background. The coefficients may vary in space. The full
density algebra satisfies this condition by differentiating its syntax,
including arbitrary finite spatial jets and inverse square roots. -/
noncomputable section
namespace ADM.Quantum.LocalHessian
open TorusSpace Wheeler HJ
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

abbrev word (w : List I) := Contact.partials w

theorem word_smul (w : List I) (a : ℝ) (f : R) : word w (a • f) = a • word w f :=
  map_smul (word w) a f

/-- A finite linear differential expression in the field components. -/
inductive Differential : (Fields J → R) → Prop where
  | term (a : R) (w : List I) (j : J) : Differential (fun v => a * word w (v j))
  | add {f g} : Differential f → Differential g → Differential (fun v => f v + g v)

theorem Differential.zero : Differential (fun _ => 0) := by
  simpa only [zero_mul] using Differential.term 0 [] none

theorem Differential.entry (j : J) : Differential (fun v => v j) := by
  simpa only [one_mul] using Differential.term 1 [] j

theorem Differential.mul {f} (h : Differential f) (c : R) :
    Differential (fun v => c * f v) := by
  induction h with
  | term a w j =>
    simpa only [mul_assoc] using Differential.term (c*a) w j
  | add _ _ hx hy => simp only [mul_add]; exact hx.add hy

theorem Differential.diff {f} (h : Differential f) (i : I) :
    Differential (fun v => chart.d i (f v)) := by
  induction h with
  | term a w j =>
    simp only [Derivation.leibniz,smul_eq_mul]
    have e (v : Fields J) : word w (v j) * chart.d i a = chart.d i a * word w (v j) :=
      mul_comm _ _
    simp_rw [e]
    exact (Differential.term a (i::w) j).add (Differential.term (chart.d i a) w j)
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy

theorem Differential.projected (j : J) :
    Differential (fun v => project region.flip v j) := by
  change Differential (fun v => (2:ℝ)⁻¹ • (v j + v (region.flip j)))
  simp_rw [Algebra.smul_def]
  exact ((Differential.entry j).add (Differential.entry (region.flip j))).mul _

theorem Differential.tangent (z : Q) (d : Density J) :
    Differential (fun v => Density.tangent z.val d (project region.flip v)) := by
  induction d with
  | coeff => exact Differential.zero
  | coord j => exact Differential.projected j
  | plus _ _ hf hg => exact hf.add hg
  | times f g hf hg =>
    exact (hf.mul (Density.atField z.val g)).add (hg.mul (Density.atField z.val f))
  | spatial i _ hf => exact hf.diff i
  | invSqrt f hf => exact hf.mul (Density.atField z.val (Density.slope (.invSqrt f)))

theorem Differential.velocity (z : Q) (a : L) :
    Differential (fun v => region.velocity z a v) :=
  Differential.tangent z (region.expr a)

def ray (F : Q → ℝ) (v : Fields J) (t : ℝ) := F (region.move (flat 0) v t)

/-- The scalar response is an ordinary second derivative on every metric
and scalar line at the flat, zero-scalar configuration. -/
structure HasLocal (F : Q → ℝ) (B : Module.End ℝ (Fields J)) : Prop where
  rows : ∀ j, Differential (fun v => B v j)
  first : ∀ v, ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (ray F v) t
  second : ∀ v, HasDerivAt (deriv (ray F v)) (pairing (B v) v) 0

theorem local_label (a : L) :
    HasLocal (ofLabel a).val (region.hess (flat 0) a) := by
  refine ⟨fun j => Differential.velocity _ (region.momenta a j),?_,?_⟩
  · exact fun v => (line_derivative (ofLabel a) (flat 0) v).mono fun _ h => h.differentiableAt
  · intro v
    have h := hessianAt_deriv (flat 0) (ofLabel a) v v
    rw [hessianAt_label] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [line_derivative (ofLabel a) (flat 0) v] with t ht
    exact ht.deriv

theorem local_integrated (a : Integrated) :
    HasLocal a.val (hessianAt (flat 0) a) := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  rw [hessianAt_label]
  exact local_label a

#print axioms local_label
#print axioms local_integrated
end ADM.Quantum.LocalHessian
