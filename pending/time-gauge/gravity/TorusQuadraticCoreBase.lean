import TorusQuadraticSplitBase
import TorusQuadraticLaunchModes
import TorusGravitonSymbolMatch

/-! Bounded truncations of the oscillator Hamiltonian in the original traveling-wave
Fock basis. The cutoff acts on the total particle number, without a site cutoff on inputs. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}

private def scalarRaise (i : AllMode) (N d : ℕ) (x : Space) (μ : AllOcc) : ℂ :=
  if μ.card + d ≤ N then raised i x μ else 0

private theorem scalarRaise_le (i : AllMode) (N d : ℕ) (x : Space) (μ : AllOcc) :
    ‖scalarRaise i N d x μ‖^2 ≤ ((N:ℝ)+1) * ‖x μ‖^2 := by
  unfold scalarRaise
  split
  next h =>
    rw [raised_sq, add_mul, one_mul, add_comm]
    have hμ : (μ.count i : ℝ) ≤ N := Nat.cast_le.mpr
      ((Multiset.count_le_card i μ).trans (by omega))
    linarith only [mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖x μ‖)]
  next => simp only [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity

private def beforeRaise (i : AllMode) (N d : ℕ) (x : Space) : Space :=
  ⟨scalarRaise i N d x, memℓp_gen (by
    have h := Summable.of_nonneg_of_le (fun μ => sq_nonneg _)
      (scalarRaise_le i N d x) ((fock_mass x).summable.mul_left _)
    simpa using h)⟩

private theorem beforeRaise_le (i : AllMode) (N d : ℕ) (x : Space) :
    ‖beforeRaise i N d x‖ ≤ Real.sqrt ((N:ℝ)+1) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hasSum_le (scalarRaise_le i N d x) (fock_mass (beforeRaise i N d x)) ((fock_mass x).mul_left ((N:ℝ)+1))

private theorem basis_cons (i : AllMode) :
    Orthonormal ℂ (fun μ => basis AllMode (i ::ₘ μ)) :=
  (basis AllMode).orthonormal.comp (fun μ => i ::ₘ μ) fun _ _ => (Multiset.cons_inj_right i).mp

/-- Raise at mode i only for incoming occupations with room d beneath cutoff N.
The single-creation case d=0 also raises from N to N+1. -/
def creation (i : AllMode) (N d : ℕ) : Space →L[ℂ] Space :=
  (basis_cons i).orthogonalFamily.linearIsometry.toContinuousLinearMap.comp
    (LinearMap.mkContinuous
      ({ toFun := beforeRaise i N d
         map_add' := by
           intro x y
           apply lp.ext
           funext μ
           change scalarRaise i N d (x+y) μ = scalarRaise i N d x μ + scalarRaise i N d y μ
           simp only [scalarRaise,raised,lp.coeFn_add,Pi.add_apply,mul_add]
           split <;> simp
         map_smul' := by
           intro z x
           apply lp.ext
           funext μ
           change scalarRaise i N d (z • x) μ = z • scalarRaise i N d x μ
           simp only [scalarRaise,raised,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
           split <;> simp [mul_left_comm] } : Space →ₗ[ℂ] Space)
      (Real.sqrt ((N:ℝ)+1)) (beforeRaise_le i N d))

theorem creation_norm (i : AllMode) (N d : ℕ) :
    ‖creation i N d‖ ≤ Real.sqrt ((N:ℝ)+1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖(basis_cons i).orthogonalFamily.linearIsometry (beforeRaise i N d x)‖ ≤ _
  rw [LinearIsometry.norm_map]
  exact beforeRaise_le i N d x

theorem creation_sum (i : AllMode) (N d : ℕ) (x : Space) :
    HasSum (fun μ : AllOcc =>
      (if μ.card + d ≤ N then raised i x μ else 0) • basis AllMode (i ::ₘ μ))
        (creation i N d x) :=
  (basis_cons i).orthogonalFamily.hasSum_linearIsometry (beforeRaise i N d x)

/-- Two opposite creators with total particle cutoff on both input and output. -/
def link (i : Site) (N : ℕ) : Space →L[ℂ] Space :=
  creation (Pair.left i) N 0 * creation (Pair.right i) N 2

/-- The anti-Wick number term retains one identity per traveling mode. -/
def countPlus (i : AllMode) (N : ℕ) : Space →L[ℂ] Space :=
  (creation i N 0).adjoint * creation i N 0

def block (s c : ℝ) (i : Site) (N : ℕ) (t : ℝ) : Space →L[ℂ] Space :=
  (Pair.A (Pair.gain s c i) t : ℂ) • (countPlus (Pair.left i) N + countPlus (Pair.right i) N) +
  (Pair.B (Pair.gain s c i) t : ℂ) • (link i N + (link i N).adjoint)

def core (s c : ℝ) (A : Finset Site) (N : ℕ) (t : ℝ) : Space →L[ℂ] Space :=
  ∑ i ∈ A, block s c i N t

#print axioms creation_norm
#print axioms core
end ADM.Quantum.Osgood.Quadratic
