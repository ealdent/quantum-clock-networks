import LatticeLiftTrig

/-! # Joint Fourier records for simultaneous TT and scale parameters -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Family (E : Type) := E → R

structure Term (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : E →L[ℝ] ℝ
  p : Lattice
  r : ℝ
  c : ℝ

def Term.size (a : (Term E)) := ∑ i, |(a.p i:ℝ)|

def Term.mass (a : (Term E)) := |a.c| * Real.exp (‖a.n‖ + a.size)

def Term.value (a : (Term E)) (s : E) : R := a.c • sine a.p (a.n s+a.r)

def Series {ι : Type} (f : (Family E)) (a : ι → (Term E)) : Prop :=
  ∀ (s : E) (x : Point), HasSum (fun i => eval x ((a i).value s)) (eval x (f s))

theorem Term.size_nonneg (a : (Term E)) : 0 ≤ a.size :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem Term.cost_le (a : (Term E)) : |a.c| ≤ a.mass :=
  le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (add_nonneg (norm_nonneg _) a.size_nonneg))

theorem Term.nonneg (a : (Term E)) : 0 ≤ a.mass := (abs_nonneg _).trans a.cost_le

theorem Term.eval_le (a : (Term E)) (s : E) (x : Point) : |eval x (a.value s)| ≤ a.mass := by
  rw [value,map_smul,smul_eq_mul,sine_eval,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans a.cost_le

#print axioms Term.eval_le
end ADM.Quantum.LatticeChart
