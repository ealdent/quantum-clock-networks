import TorusCanonicalSingularLetter

/-! Separation of Fock ensembles by the same bounded neutral projections. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

open AntiWick.Infinite (vacuum vacuum_unit)
variable {v : ↥neutral}

variable {ι κ : Type*} {Y : ι → ↥neutral} {Z : κ → ↥neutral} {d b : ℝ}
open Singular (mass)
open Pair.Escape (project_le project_distance)

def calibratedMass (s c t : ℝ) (Y : ι → ↥neutral) (n : ℕ) :=
  ∑' j, ‖witness s c t n (Y j)‖^2

theorem witness_bound (s : ℝ) (hc : c ≠ 0) (t : ℝ) (n : ℕ) (x : ↥neutral) :
    ‖witness s c t n x‖^2 ≤
      2 * (‖x‖^2 - ‖clear (wedge n) x‖^2) + 2 * decay s c n * ‖x‖^2 := by
  have he := estimate hc (meter_spec s c (wedge n) t) (Finset.Subset.refl _) x
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  unfold error
  rw [clear,←project_distance]
  have ha (u v : ℝ) : (u+v)^2 ≤ 2*u^2 + 2*v^2 := by nlinarith [sq_nonneg (u-v)]
  refine (ha _ _).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ decay s c n from (Real.exp_pos _).le),mul_assoc 2]

theorem ensemble_bound (s : ℝ) (hc : c ≠ 0) (t : ℝ) (n : ℕ)
    (hy : HasSum (fun j => ‖Y j‖^2) d) :
    calibratedMass s c t Y n ≤
      2 * (d - mass Y (wedge n)) + 2 * decay s c n * d := by
  have hq : HasSum (fun j => ‖clear (wedge n) (Y j)‖^2) (mass Y (wedge n)) :=
    (Summable.of_nonneg_of_le (fun j => sq_nonneg _)
      (fun j => pow_le_pow_left₀ (norm_nonneg _) (project_le (quiet (wedge n)) (Y j)) 2)
      hy.summable).hasSum
  have ht := ((hy.sub hq).mul_left 2).add (hy.mul_left (2 * decay s c n))
  have hl := fun j => witness_bound s hc t n (Y j)
  exact hasSum_le hl (Summable.of_nonneg_of_le (fun j => sq_nonneg _) hl ht.summable).hasSum ht

theorem ensemble_zero (s : ℝ) (hc : c ≠ 0) (τ : ℕ → ℝ)
    (hy : HasSum (fun j => ‖Y j‖^2) d) :
    Tendsto (fun n => calibratedMass s c (τ n) Y n) atTop (𝓝 0) := by
  have hl := ((tendsto_const_nhds (x:=d)).sub (wedge_vacates.mass_limit hy)).const_mul 2
  have hr := ((decay_zero s c).const_mul 2).mul_const d
  refine squeeze_zero (fun n => tsum_nonneg (fun j => sq_nonneg _))
    (fun n => ensemble_bound s hc (τ n) n hy) ?_
  simpa using hl.add hr

/-- On every fixed unit ensemble the other readings give the opposite
limit, including for the vacuum and constant launch time. -/
theorem maximal_gap (s : ℝ) (hc : c ≠ 0) (τ : ℕ → ℝ)
    (hy : HasSum (fun j => ‖Y j‖^2) 1) (hz : HasSum (fun j => ‖Z j‖^2) 1) :
    Tendsto (fun n => mass Y (wedge n) - calibratedMass s c (τ n) Z n) atTop (𝓝 1) := by
  simpa using (wedge_vacates.mass_limit hy).sub (ensemble_zero s hc τ hz)

/-- In fact no nonzero diagonal Fock measure can be dominated on these events. -/
theorem no_diagonal_part {p : AllOcc → ℝ} (s : ℝ) (hc : c ≠ 0) (τ : ℕ → ℝ)
    (hy : HasSum (fun j => ‖Y j‖^2) d) (hn : ∀ μ, 0 ≤ p μ) (hp : HasSum p b)
    (hd : ∀ᶠ n in atTop, vacancy (wedge n) p ≤ calibratedMass s c (τ n) Y n) : b ≤ 0 :=
  le_of_tendsto_of_tendsto (wedge_vacates.vacancy_limit hn hp) (ensemble_zero s hc τ hy) hd

/-- An arbitrary calibrated vector state cannot contain a nonzero
ordinary normal part, already on the vacancy projectors. -/
theorem no_mixed_part (s : ℝ) (hc : c ≠ 0) (τ : ℕ → ℝ) (x : ↥neutral)
    (hy : HasSum (fun j => ‖Y j‖^2) d)
    (hd : ∀ᶠ n in atTop, mass Y (wedge n) ≤ (⟪x,witness s c (τ n) n x⟫_ℂ).re) :
    d ≤ 0 := by
  have h : Tendsto (fun n => ⟪x,witness s c (τ n) n x⟫_ℂ) atTop (𝓝 ⟪x,(0:↥neutral)⟫_ℂ) :=
    tendsto_const_nhds.inner (witness_zero s hc τ x)
  rw [inner_zero_right] at h
  exact le_of_tendsto_of_tendsto (wedge_vacates.mass_limit hy) ((Complex.continuous_re.tendsto _).comp h) hd

#print axioms ensemble_bound
#print axioms maximal_gap
#print axioms no_diagonal_part
#print axioms no_mixed_part

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
