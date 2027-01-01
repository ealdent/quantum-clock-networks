import SplitADMTrace

/-!
A nonzero test of the field-dependent shift. On q = cI and P¹¹ = sin x₁
the two-normal value is −c¹⁵. The additional bracket with trace momentum
distinguishes this result from freezing the shift at c = 1.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

namespace Probe

def iso (a : ℝ) : Tensor R := constR R a • delta
def wave : Tensor R := fun i j => if i = 0 then (if j = 0 then sn 0 else 0) else 0
def data (a : ℝ) : Data := bundle (iso a) wave

private theorem iso_sym (a : ℝ) : Sym (iso a) :=
  fun i j => congrArg (constR R a * ·) (delta_sym i j)

private theorem wave_sym : Sym wave := by
  intro i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [wave,hi,hj]

theorem beta_component (a : ℝ) :
    beta chart (iso a) 1 (sn 0) 0 = constR R (a^14) * cs 0 := by
  rw [beta, Torus.w_f]
  simp [iso, det, cof, delta, applyVec, Fin.sum_univ_three, constR]
  ring

private theorem sine_sq : avg (sn 0 ^ 2) = 1/2 := by
  have h := congrArg avg (circle 0)
  rw [map_add, avg_one, Torus.avg_sq] at h
  linarith

theorem wave_value (a b : ℝ) (X : Vec R) (hx : X 0 = constR R b * cs 0) :
    avg (pair wave (lie chart X (iso a))) = -(a*b) := by
  have hp : pair wave (lie chart X (iso a)) = constR R (-2*(a*b)) * sn 0 ^ 2 := by
    simp [pair, wave, iso, lie, delta, Fin.sum_univ_three, hx, d_const, d_cs,
      Derivation.leibniz]
    simp only [constR, map_mul, map_neg, map_ofNat]
    ring
  rw [hp]
  have e := average_const Torus.cell (-2*(a*b)) (sn 0 ^ 2)
  change avg _ = -2*(a*b) * avg (sn 0 ^ 2) at e
  rw [e, sine_sq]
  ring

theorem beta_value (a : ℝ) : gen (betaShift 1 (sn 0)) (data a) = -(a^15) := by
  rw [gen, val_betaShift, data, metric_bundle (iso_sym a), momentum_bundle _ wave_sym,
    wave_value a _ _ (beta_component a)]
  ring

theorem fork_value (a : ℝ) : pb (normal 1) (normal (sn 0)) (data a) = -(a^15) :=
  (congrFun (CC 1 (sn 0)) (data a)).trans (beta_value a)

def fixed : E := shift (beta chart (iso 1) 1 (sn 0))

theorem fixed_value (a : ℝ) : gen fixed (data a) = -a := by
  rw [gen, fixed, val_shift, data, metric_bundle (iso_sym a), momentum_bundle _ wave_sym,
    wave_value a _ _ (beta_component 1)]
  ring

theorem data_line (a t : ℝ) : data a + t • bundle delta 0 = data (a+t) := by
  funext j
  obtain ⟨⟨i,k⟩,b⟩ := j
  cases b with
  | true => simp [data, bundle]
  | false =>
    change constR R a * delta i k + t • (delta i k : R) = constR R (a+t) * delta i k
    rw [constR, constR, map_add, add_mul, Algebra.smul_def]

theorem trace_beta (a : ℝ) :
    pb (betaShift 1 (sn 0)) traceP (data a) = -(15 * a^14) := by
  have h := trace_derivative (betaShift 1 (sn 0)) (data a)
  simp only [data_line, beta_value] at h
  exact h.unique (by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add a).pow 15).neg)

theorem trace_fixed (a : ℝ) : pb fixed traceP (data a) = -1 := by
  have h := trace_derivative fixed (data a)
  simp only [data_line, fixed_value] at h
  exact h.unique (((hasDerivAt_id (0 : ℝ)).const_add a).neg)

/-- The two-normal bracket, the independently regulated shift, and
the frozen control have distinct next-bracket limits at unit metric. -/
theorem test_limits :
    let u := fun n => restrict n (data 1)
    let A := fun n => (normal 1).grid n
    let M := fun n => (normal (sn 0)).grid n
    let Z := fun n => traceP.grid n
    Tendsto (fun n => poisson (A n) (M n) (u n)) atTop (𝓝 (-1)) ∧
    Tendsto (fun n => poisson (poisson (A n) (M n)) (Z n) (u n)) atTop (𝓝 (-15)) ∧
    Tendsto (fun n => poisson ((betaShift 1 (sn 0)).grid n) (Z n) (u n)) atTop (𝓝 (-15)) ∧
    Tendsto (fun n => poisson (fixed.grid n) (Z n) (u n)) atTop (𝓝 (-1)) := by
  have h := (Tree.fork (C 1) (C (sn 0))).limit (data 1)
  have e := (Tree.fork (.fork (C 1) (C (sn 0))) (.leaf traceP)).limit (data 1)
  have k := (Tree.fork (B 1 (sn 0)) (.leaf traceP)).limit (data 1)
  have w := (Tree.fork (.leaf fixed) (.leaf traceP)).limit (data 1)
  have h₁ : (Tree.fork (C 1) (C (sn 0))).continuum (data 1) = -1 := by
    simpa using fork_value 1
  have h₂ : (Tree.fork (B 1 (sn 0)) (.leaf traceP)).continuum (data 1) = -15 := by
    simpa using trace_beta 1
  have h₃ : (Tree.fork (.leaf fixed) (.leaf traceP)).continuum (data 1) = -1 := trace_fixed 1
  rw [h₁] at h
  rw [CC_inside, h₂] at e
  rw [h₂] at k
  rw [h₃] at w
  exact ⟨h,e,k,w⟩

#print axioms beta_component
#print axioms wave_value
#print axioms beta_value
#print axioms fork_value
#print axioms fixed_value
#print axioms data_line
#print axioms trace_beta
#print axioms trace_fixed
#print axioms test_limits

end Probe

end ADM.SplitADM
