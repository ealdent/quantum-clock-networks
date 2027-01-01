import LatticeLiftStep

/-! # A single sequence of Fourier coefficients for all truncation orders -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
open LatticeCharge (Site Data charge)

def partialSum (A : ℕ → Tensor R) (n : ℕ) (t : ℝ) : Tensor R :=
  ∑ i ∈ Finset.range (n+1), t^(i+1) • A i

theorem partial_zero (A : ℕ → Tensor R) (t : ℝ) : partialSum A 0 t = t • A 0 := by
  simp [partialSum]

theorem partial_succ (A : ℕ → Tensor R) (n : ℕ) (t : ℝ) :
    partialSum A (n+1) t = partialSum A n t + t^(n+2) • A (n+1) :=
  Finset.sum_range_succ _ _

/-- Index zero denotes the coefficient of t. Subsequent indices are corrections. -/
structure Lift (S : Finset Site) (x p : Data) (c : ℝ) (A : ℕ → Tensor R) : Prop where
  tangent : A 0 = metricField S p
  correction : ∀ n : ℕ, Correction (A (n+1))
  exact_order : ∀ n, Stage (metricField S x) c n (partialSum A n) (A n)

structure Truncation (S : Finset Site) (x : Data) (c : ℝ) (n : ℕ) where
  body : ℝ → Tensor R
  last : Tensor R
  valid : Stage (metricField S x) c n body last

variable {S : Finset Site} {x p : Data} {c : ℝ}

def prolong {n : ℕ} (hc : c ≠ 0) (a : Truncation S x c n) : Truncation S x c (n+1) where
  body t := a.body t + t^(n+2) • (a.valid.extend hc).choose
  last := (a.valid.extend hc).choose
  valid := (a.valid.extend hc).choose_spec.2

def chain (hc : c ≠ 0) (hz : charge S x p = 0) : (n : ℕ) → Truncation S x c n
  | 0 => ⟨fun t => t • metricField S p,metricField S p,
      start_stage S x p c (fun j => congrFun hz j)⟩
  | n+1 => prolong hc (chain hc hz n)

def coeff (hc : c ≠ 0) (hz : charge S x p = 0) (n : ℕ) := (chain hc hz n).last

theorem chain_eq (hc : c ≠ 0) (hz : charge S x p = 0) (n : ℕ) :
    (chain hc hz n).body = partialSum (coeff hc hz) n := by
  induction n with
  | zero =>
    funext t
    rw [partial_zero]
    rfl
  | succ n ih =>
    funext t
    rw [partial_succ,← ih]
    rfl

theorem lift (hc : c ≠ 0) (hz : charge S x p = 0) : Lift S x p c (coeff hc hz) := by
  refine ⟨rfl,fun n => ?_,fun n => ?_⟩
  · exact ((chain hc hz n).valid.extend hc).choose_spec.1
  · rw [← chain_eq]
    exact (chain hc hz n).valid

theorem Lift.necessary {A : ℕ → Tensor R} (ha : Lift S x p c A) : charge S x p = 0 := by
  ext j
  have he := (ha.exact_order 0).mean j
  rw [ha.tangent,charge_mean] at he
  exact he

theorem lift_iff (S : Finset Site) (x p : Data) (hc : c ≠ 0) :
    (∃ A, Lift S x p c A) ↔ charge S x p = 0 :=
  ⟨fun ⟨_,ha⟩ => ha.necessary,fun hz => ⟨_,lift hc hz⟩⟩

#print axioms lift
#print axioms lift_iff
end ADM.Quantum.LatticeLift
