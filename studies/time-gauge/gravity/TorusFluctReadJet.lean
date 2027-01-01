import TorusFluctReadBase

/-! # Signal derivative as a continuous function of the two entries and their derivatives -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

abbrev EntryJet := (ℝ × ℝ) × (ℝ × ℝ)

def readJet (F : Table) (t : ℝ) : EntryJet :=
  (entries F t, ((deriv (F 0 0) t).re,(deriv (F 0 1) t).im))

def slope (p : EntryJet) : ℝ :=
  ((Real.sqrt 2 * p.2.2) * p.1.1^3 -
    (Real.sqrt 2 * p.1.2) * (3*p.1.1^2*p.2.1)) / (p.1.1^3)^2

theorem slope_continuous {p : EntryJet} (hp : 0 < p.1.1) : ContinuousAt slope p := by
  unfold slope
  apply ContinuousAt.div <;> first | fun_prop | positivity

theorem read_deriv {F : Table} (hp : 0 < (entries F t).1)
    (hP : DifferentiableAt ℝ (F 0 0) t) (hQ : DifferentiableAt ℝ (F 0 1) t) :
    HasDerivAt (fun u => recover (entries F u)) (slope (readJet F t)) t := by
  have h₁ : HasDerivAt (fun u => (F 0 0 u).re) (deriv (F 0 0) t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hP.hasDerivAt
  have h₂ : HasDerivAt (fun u => (F 0 1 u).im) (deriv (F 0 1) t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ hQ.hasDerivAt
  have h : (F 0 0 t).re ^ 3 ≠ 0 := pow_ne_zero _ hp.ne'
  simpa only [Nat.cast_ofNat,Nat.reduceSub] using
    (h₂.const_mul (Real.sqrt 2)).div (h₁.fun_pow 3) h

theorem slope_solution (a t : ℝ) : slope (readJet (solution a) t) = lambda a t := by
  have h := read_deriv (solution_re_pos a t) (solution_deriv a 0 0 t).differentiableAt
    (solution_deriv a 0 1 t).differentiableAt
  simp only [recover_solution] at h
  exact h.unique (elapsed_deriv a t)

theorem solution_continuous (a : ℝ) (n m : ℕ) : Continuous (solution a n m) :=
  continuous_iff_continuousAt.mpr fun t => (solution_deriv a n m t).continuousAt

theorem deriv_solution_continuous (a : ℝ) (n m : ℕ) : Continuous (deriv (solution a n m)) := by
  have e : deriv (solution a n m) = fun t =>
      rhs a t (fun i j => solution a i j t) n m := funext fun t => (solution_deriv a n m t).deriv
  rw [e]
  unfold rhs lambda
  have h₀ := solution_continuous a n m
  have h₁ := solution_continuous a (n+1) m
  have h₂ := solution_continuous a (n-1) m
  have h₃ := solution_continuous a n (m+1)
  have h₄ := solution_continuous a n (m-1)
  apply Continuous.mul
  · fun_prop
  exact ((((continuous_const.mul h₀).sub (continuous_const.mul h₁)).sub
    (continuous_const.mul h₂)).add (continuous_const.mul h₃)).add
      (continuous_const.mul h₄)

theorem jet_continuous (a : ℝ) : Continuous (readJet (solution a)) := by
  unfold readJet entries
  exact ((Complex.continuous_re.comp (solution_continuous a 0 0)).prodMk
    (Complex.continuous_im.comp (solution_continuous a 0 1))).prodMk
    ((Complex.continuous_re.comp (deriv_solution_continuous a 0 0)).prodMk
      (Complex.continuous_im.comp (deriv_solution_continuous a 0 1)))

#print axioms read_deriv
#print axioms slope_solution
#print axioms jet_continuous

end ADM.Quantum.Osgood.Fluct
