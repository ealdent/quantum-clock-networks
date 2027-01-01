import ADMTorus

/-!
# A trace obstruction on actual vacuum constraint data

For every λ>1/3 there are smooth zero-potential vacuum data on the
three-torus with nonconstant momentum trace solving H and D. Two
ordinary lapses give bracket 1-2λ. No linearization of the constraint
surface is needed. The value 1/3 separates the indefiniteness regimes
of the kinetic form in the Hamiltonian convention used here.
-/
noncomputable section
namespace ADM.Torus
open TorusSpace Metric
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

theorem eval_const (x : Point) (a : ℝ) : eval x (constR R a) = a := rfl

theorem eval_half (x : Point) : eval x (half R) = 1/2 := rfl

/-- Spatially constant part D and transverse wave amplitudes u,t. -/
def vacuum (l D u t : ℝ) : State R :=
  data (constR R ((1 - 2*l)*D))
    (constR R (l*D) + constR R ((1+u)/2) * f)
    (constR R (l*D) + constR R ((1-u)/2) * f)
    (constR R (t/2) * c) 0 0

theorem vacuum_trace (l D u t : ℝ) : flat.tau (vacuum l D u t) = constR R D + f := by
  unfold vacuum
  rw [tau_data]
  apply eval_ext
  intro x
  simp only [map_add, map_mul, eval_const]
  ring

theorem vacuum_momentum (l D u t : ℝ) : flat.divP (vacuum l D u t).P = 0 := by
  unfold vacuum
  simp only [data, div_block]
  funext i
  fin_cases i <;>
    simp [f, c, Derivation.leibniz, d_const, d_sn, d_cs]

/-- The two numerical conditions cancel respectively the oscillating
part and the constant part of the kinetic energy. -/
def Fits (l D u t : ℝ) : Prop :=
  1 - 2*l + u^2 - t^2 = 0 ∧ (1 - 2*l)*(1 - 3*l)*D^2 + t^2/2 = 0

theorem coefficients {l : ℝ} (hl : 1/3 < l) : ∃ D u t, Fits l D u t := by
  by_cases h : 1/2 ≤ l
  · refine ⟨0, Real.sqrt (2*l-1), 0, ?_⟩
    unfold Fits
    rw [Real.sq_sqrt (by linarith : 0 ≤ 2*l-1)]
    constructor <;> ring
  · have hp : 0 < 2*(3*l-1) := by linarith
    refine ⟨1 / Real.sqrt (2*(3*l-1)), 0, Real.sqrt (1-2*l), ?_⟩
    unfold Fits
    rw [div_pow, Real.sq_sqrt hp.le, Real.sq_sqrt (by linarith : 0 ≤ 1-2*l)]
    constructor
    · ring
    · linear_combination -(1 - 2*l)/2 * (div_mul_cancel₀ ((1:ℝ)^2) hp.ne')

theorem vacuum_hamiltonian (p : Coupling) (hl : p.Λ = 0)
    {D u t : ℝ} (fit : Fits p.lam D u t) :
    flat.energy (vacuum p.lam D u t) p = 0 := by
  have zero : grad chart 0 = 0 := funext fun _ => map_zero _
  have zero' : dot (0 : Vec R) 0 = 0 := by simp [dot]
  unfold vacuum
  rw [energy_data, zero, zero']
  apply eval_ext
  intro x
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat, eval_const, hl]
  have e := congrArg (eval x) (circle 0)
  rw [map_add, map_pow, map_pow, map_one] at e
  unfold f c
  linear_combination fit.2 + (eval x (sn 0))^2 / 2 * fit.1 + t^2 / 2 * e

theorem vacuum_solution (p : Coupling) (hl : p.Λ = 0) {D u t : ℝ} (fit : Fits p.lam D u t) :
    flat.Constrained (vacuum p.lam D u t) p cell := by
  apply constraints_suffice _ _ _ _ (vacuum_hamiltonian p hl fit)
  rw [vacuum_momentum, smul_zero, show (vacuum p.lam D u t).ρ = 0 from rfl, zero_smul]

/-- A nonzero normal bracket on a vacuum solution whenever λ≠1/2,
λ>1/3. Both lapse functions are smooth and periodic. -/
theorem vacuum_test (p : Coupling) (hl : p.Λ = 0) (ht : 1/3 < p.lam) :
    ∃ z : State R, z.φ = 0 ∧ z.ρ = 0 ∧ z.V = 0 ∧ z.Vφ = 0 ∧
      flat.Constrained z p cell ∧ flat.canonicalBracket z p cell 1 f = 1 - 2*p.lam := by
  obtain ⟨D,u,t,fit⟩ := coefficients ht
  let z := vacuum p.lam D u t
  have hz := vacuum_solution p hl fit
  have h := trace_test z D (vacuum_trace _ _ _ _)
  have hm : flat.matterTest z cell 1 f = 0 := by simp [matterTest, z, vacuum, data]
  refine ⟨z, rfl, rfl, rfl, rfl, hz, ?_⟩
  rw [bracket, h, hm, hz.2]
  ring

#print axioms coefficients
#print axioms vacuum_trace
#print axioms vacuum_solution
#print axioms vacuum_test
end ADM.Torus
