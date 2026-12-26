import Formal.ClockWallDimension
import Formal.ClockCloseness

/-!
The distance characterization of orthogonality uses the full kernel.
Thus the Rayleigh quotient below excludes every zero mode, also when
the ground state is degenerate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
omit [NeZero n] [NeZero q] [Fact (2 < n)] in
theorem normal_iff {X : Type} [Fintype X] (v u : X → ℂ) :
    dot v u = 0 ↔ ∀ c : ℂ, weight u ≤ weight (fun x => u x - c * v x) := by
  constructor
  · intro k c
    rw [difference,k,mul_zero,Complex.zero_re,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg (Complex.normSq_nonneg _) (positive _))
  intro h
  rcases (positive v).eq_or_lt with r|t
  · have a := cauchy v u
    rw [← r,zero_mul] at a
    exact Complex.normSq_eq_zero.mp (a.antisymm (Complex.normSq_nonneg _))
  have a := h (dot v u / (weight v:ℂ))
  rw [difference,Complex.normSq_div,Complex.normSq_ofReal,map_div₀,Complex.conj_ofReal,
    div_mul_eq_mul_div (conj (dot v u)),mul_comm (conj (dot v u)),Complex.mul_conj,
    ← Complex.ofReal_div,Complex.ofReal_re] at a
  apply Complex.normSq_eq_zero.mp
  field_simp at a
  linarith [Complex.normSq_nonneg (dot v u)]

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))

def normal (u : Wave n q B) := ∀ v, joint F h v = 0 → dot (pack v) (pack u) = 0

def ratios (F : Board (graph n) B) (h : Program.Field (ZMod n)) (q : ℕ) [NeZero q] : Set ℝ :=
  {r | ∃ u : Wave n q B, normal F h u ∧ 0 < mass u ∧ joint F h u / mass u = r}

def excitation (F : Board (graph n) B) (h : Program.Field (ZMod n)) (q : ℕ) [NeZero q] :=
  sInf (ratios F h q)

theorem measured_mass (u : Wave n q B) : weight (pack u) = mass u := by
  rw [weight,Fintype.sum_prod_type]; rfl

variable (e : (n:ZMod q) ≠ 0)
include e

theorem no_projection (u : Wave n q B) :
    normal F h u ↔ ∀ g, mass u ≤ sqDistance u (zeroMap F h q g) := by
  constructor
  · intro t g
    have a := (normal_iff _ _).mp (t _ ((all_ground F h e _).mpr ⟨g,rfl⟩)) 1
    simp only [one_mul,measured_mass] at a
    rw [sqDistance,← measured_mass (fun p z => _ - _)]
    exact a
  intro k v h0
  obtain ⟨g,rfl⟩ := (all_ground F h e v).mp h0
  refine (normal_iff _ _).mpr fun c => ?_
  have a := k (c • g)
  rw [map_smul,sqDistance,← measured_mass (fun p z => _ - _)] at a
  rw [measured_mass]
  exact a

theorem lower_control {u : Wave n q B} (z : normal F h u) :
    mass u ≤ branchFactor n (baseRate (n.lcm q))⁻¹ * joint F h u :=
  ((no_projection F h e u).mp z _).trans (whole_fit F h e u)

end ClockNetwork.Wall
