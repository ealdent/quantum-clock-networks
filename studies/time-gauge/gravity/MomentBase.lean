import ShapeTowerBase

/-! # Euler moments on positive field ranges -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130


/-- Simultaneous convergence of all finite Euler derivatives. -/
def Approximates (α : ℂ) (a b : ℝ) (F : ℕ → ℕ →₀ ℂ) :=
  ∀ k : ℕ, TendstoUniformlyOn
    (fun n (x : ℝ) => (F n).sum (fun j c => c * (j:ℂ)^k * (x:ℂ)^j))
    (fun x : ℝ => α^k * Complex.exp (α * (Real.log x:ℂ))) atTop (Set.Icc a b)

/-- A real smooth torus label viewed in the continuous complex algebra. -/
def asComplex (Y : R) : C(Point,ℂ) :=
  ⟨fun x => (eval x Y : ℂ),Complex.continuous_ofReal.comp (smooth Y).continuous⟩

theorem asComplex_apply (Y : R) (x : Point) : asComplex Y x = (eval x Y:ℂ) := rfl

def exponent (α : ℂ) (Y : R) (h : ∀ x, 0 < eval x Y) : C(Point,ℂ) :=
  ⟨fun x => Complex.exp (α * (Real.log (eval x Y):ℂ)),
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((smooth Y).continuous.log fun x => (h x).ne')))⟩

theorem exponent_apply (α : ℂ) (Y : R) (h : ∀ x, 0 < eval x Y) (x : Point) :
    exponent α Y h x = Complex.exp (α * (Real.log (eval x Y):ℂ)) := rfl

variable {a b : ℝ} {α : ℂ} {F : ℕ → ℕ →₀ ℂ}

theorem Approximates.powers (h : Approximates α a b F)
    {Y : R} (hy : ∀ x, eval x Y ∈ Set.Icc a b) (pos : ∀ x, 0 < eval x Y) (k : ℕ) :
    Tendsto (fun n => (F n).sum (fun j c => (c * (j:ℂ)^k) • asComplex (Y^j))) atTop
      (𝓝 (α^k • exponent α Y pos)) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K _
  have e := ((h k).comp (fun x => eval x Y)).mono
    (show K ⊆ (fun x => eval x Y) ⁻¹' Set.Icc a b from fun x _ => hy x)
  simpa only [Function.comp_def,Finsupp.sum,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,exponent_apply,asComplex_apply,map_pow,
    Complex.ofReal_pow] using e

theorem Approximates.polynomial (h : Approximates α a b F)
    {Y : R} (hy : ∀ x, eval x Y ∈ Set.Icc a b) (pos : ∀ x, 0 < eval x Y) (f : ℂ[X]) :
    Tendsto (fun n => (F n).sum (fun j c => (c * f.eval (j:ℂ)) • asComplex (Y^j))) atTop
      (𝓝 (f.eval α • exponent α Y pos)) := by
  induction f using Polynomial.induction_on' with
  | add f g ih ik =>
    have a (x y : ℂ) (u : C(Point,ℂ)) : (x+y) • u = x • u + y • u := by
      apply ContinuousMap.ext
      intro x
      simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,add_mul]
    simp only [Polynomial.eval_add,mul_add,a,Finsupp.sum_add]
    exact ih.add ik
  | monomial k z =>
    have e (x y : ℂ) : x * (z*y) = z*(x*y) := by ring
    have a (y : ℂ) (u : C(Point,ℂ)) : (z*y) • u = z • y • u := mul_smul _ _ _
    simp only [Polynomial.eval_monomial,e,a,←Finsupp.smul_sum]
    exact (h.powers hy pos k).const_smul z

#print axioms Approximates.powers
#print axioms Approximates.polynomial
end ADM.Quantum.Response.Mellin
