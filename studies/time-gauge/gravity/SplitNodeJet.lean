import SplitNodeJetBasis
import ADMFields

/-! Prescribe all first jets of smooth periodic vector fields on a finite lattice. -/
noncomputable section
namespace ADM.Split.NodeJet
open SplitLimit TorusSpace Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

/-- Realize the scalar value and the three first partials independently. -/
def scalar (A : Site n → ℝ) (D : Axis → Site n → ℝ) : R :=
  ∑ x, (A x • valueBasis x + ∑ i, D i x • basis x i)

theorem scalar_value (A : Site n → ℝ) (D : Axis → Site n → ℝ) (s : Site n) :
    sample n (scalar A D) s = A s := by
  have hv (x : Site n) := valueBasis_value x s
  have hb (x : Site n) (i : Axis) := basis_value x i s
  unfold sample at *
  simp only [scalar, map_sum, map_add, map_smul, smul_eq_mul, hv, hb, mul_zero,
    sum_const_zero, add_zero, mul_ite, mul_one, sum_ite_eq, mem_univ, if_true]

theorem scalar_derivative (A : Site n → ℝ) (D : Axis → Site n → ℝ)
    (j : Axis) (s : Site n) :
    sample n (chart.d j (scalar A D)) s = D j s := by
  have hv (x : Site n) := valueBasis_derivative x j s
  have hb (x : Site n) (i : Axis) := basis_derivative x i j s
  unfold sample at *
  simp only [scalar, map_sum, map_add, Derivation.map_smul, map_smul,
    smul_eq_mul, hv, hb, mul_zero, zero_add]
  rw [sum_eq_single_of_mem s (mem_univ s)]
  · simp [mul_ite]
  · intro x _ h
    simp [Ne.symm h]

/-- `D a i s` prescribes the derivative in direction `i` of component `a` at site `s`. -/
def realize (A : Axis → Site n → ℝ) (D : Axis → Axis → Site n → ℝ) : Vec R :=
  fun a => scalar (A a) (D a)

theorem realize_value (A : Axis → Site n → ℝ) (D : Axis → Axis → Site n → ℝ)
    (a : Axis) (s : Site n) :
    sample n (realize A D a) s = A a s :=
  scalar_value _ _ _

theorem realize_derivative (A : Axis → Site n → ℝ) (D : Axis → Axis → Site n → ℝ)
    (a i : Axis) (s : Site n) :
    sample n (chart.d i (realize A D a)) s = D a i s :=
  scalar_derivative _ _ _ _

theorem prescribe (A : Axis → Site n → ℝ) (D : Axis → Axis → Site n → ℝ) :
    ∃ V : Vec R, (∀ a s, sample n (V a) s = A a s) ∧
      ∀ a i s, sample n (chart.d i (V a)) s = D a i s :=
  ⟨realize A D, realize_value A D, realize_derivative A D⟩

theorem prescribe_zero (D : Axis → Axis → Site n → ℝ) :
    ∃ V : Vec R, (∀ a s, sample n (V a) s = 0) ∧
      ∀ a i s, sample n (chart.d i (V a)) s = D a i s :=
  prescribe (fun _ _ => 0) D

/-- A unit derivative in one component and direction at one site. -/
def spike (x : Site n) (a i : Axis) : Vec R :=
  fun b => if b = a then basis x i else 0

theorem spike_value (x : Site n) (a i b : Axis) (s : Site n) :
    sample n (spike x a i b) s = 0 := by
  by_cases h : b = a
  · simp only [spike, if_pos h, basis_value]
  · simp [spike, h, sample]

theorem spike_derivative (x : Site n) (a i b j : Axis) (s : Site n) :
    sample n (chart.d j (spike x a i b)) s = if b = a ∧ s = x ∧ j = i then 1 else 0 := by
  by_cases h : b = a
  · simp [spike, h, basis_derivative]
  · simp [spike, h, sample]

#print axioms scalar
#print axioms scalar_value
#print axioms scalar_derivative
#print axioms realize
#print axioms realize_value
#print axioms realize_derivative
#print axioms prescribe
#print axioms prescribe_zero
#print axioms spike
#print axioms spike_value
#print axioms spike_derivative

end ADM.Split.NodeJet
