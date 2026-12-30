import TorusOsgoodClock

/-! # Even-sector matrix elements of a single sheared mode -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter
open scoped Topology ComplexConjugate

abbrev Family := ℝ → ℕ → ℕ → ℝ → ℂ

def lambda (a t : ℝ) : ℝ := a * Real.exp (-(3*t))

def elapsed (a t : ℝ) : ℝ := a * (1 - Real.exp (-(3*t))) / 3

def b (n : ℕ) : ℝ := Real.sqrt ((2*(n:ℝ)+1) * (2*(n:ℝ)+2)) / 2

def d (n : ℕ) : ℝ := Real.sqrt ((2*(n:ℝ)) * (2*(n:ℝ)-1)) / 2

def rhs (a t : ℝ) (X : ℕ → ℕ → ℂ) (n m : ℕ) : ℂ :=
  Complex.I * (lambda a t : ℂ) *
    ((2*(n:ℂ) - 2*(m:ℂ))*X n m - b n*X (n+1) m - d n*X (n-1) m
      + b m*X n (m+1) + d m*X n (m-1))

def Residual (a T : ℝ) (R : Family) : Prop :=
  ∀ n m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ t : ℝ, |t| ≤ T → ∃ z : ℂ, HasDerivAt (R h n m) z t ∧
      ‖z - rhs a t (fun i j => R h i j t) n m‖ ≤ ε

structure Approx (a T : ℝ) (R : Family) : Prop where
  bound : ∀ h : ℝ, 0 < h → ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ T → ‖R h n m t‖ ≤ 1
  initial : ∀ h : ℝ, 0 < h → ∀ n m : ℕ,
    R h n m 0 = if n = 0 ∧ m = 0 then 1 else 0
  residual : Residual a T R

def c : ℕ → ℝ
  | 0 => 1
  | n+1 => c n * Real.sqrt ((2*(n:ℝ)+1) / (2*(n:ℝ)+2))

def w (x : ℝ) : ℂ := Complex.I * x / (1 + Complex.I * x)

def solution (a : ℝ) (n m : ℕ) (t : ℝ) : ℂ :=
  (c n : ℂ) * c m * conj (w (elapsed a t)) ^ n * w (elapsed a t) ^ m /
    (Real.sqrt (1 + elapsed a t ^ 2) : ℂ)

#print axioms rhs
#print axioms Approx
#print axioms solution

end ADM.Quantum.Osgood.Fluct
