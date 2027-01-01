import TorusRateRules

/-! # Algebra of local expressions with analytic coefficients -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Local
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli.Hamilton.Force (density)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {a : State} {z : State → Q} {u v : State → R} {f g : State → L}

theorem Regular.zero : Regular a z (fun _ => (0:L)) := by
  simpa only [map_zero] using (Regular.constant (z:=z) (a:=a) JointAt.zero)

theorem Regular.one : Regular a z (fun _ => (1:L)) := by
  simpa only [map_one] using (Regular.constant (z:=z) (a:=a) JointAt.one)

theorem Regular.two : Regular a z (fun _ => (2:L)) := by
  simpa only [one_add_one_eq_two] using
    (Regular.one (z:=z) (a:=a)).add Regular.one

theorem Regular.real (r : ℝ) : Regular a z (fun _ => algebraMap ℝ L r) := by
  simpa only [Algebra.smul_def,mul_one,AlgHom.commutes] using
    (Regular.constant (z:=z) (a:=a) (JointAt.one.scale r))

theorem Regular.smul (hf : Regular a z f) (r : ℝ) : Regular a z (fun s => r • f s) := by
  simp only [Algebra.smul_def]
  exact (Regular.real r).mul hf

theorem Regular.neg (hf : Regular a z f) : Regular a z (fun s => -f s) := by
  have he (y : L) : (-1:ℝ) • y = -y := by rw [Algebra.smul_def,map_neg,map_one]; ring
  simpa only [he] using hf.smul (-1)

theorem Regular.sub (hf : Regular a z f) (hg : Regular a z g) :
    Regular a z (fun s => f s - g s) := by
  have he (x y : L) : x-y = x + -y := by ring
  simp only [he]
  exact hf.add hg.neg

theorem Regular.pow (hf : Regular a z f) (n : ℕ) :
    Regular a z (fun s => f s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Regular.one (z:=z) (a:=a))
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem Regular.sum {ι : Type} {F : State → ι → L} (S : Finset ι)
    (h : ∀ i, Regular a z (fun s => F s i)) : Regular a z (fun s => ∑ i ∈ S, F s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Regular.zero
  | @insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

#print axioms Regular.real
#print axioms Regular.sub
#print axioms Regular.sum

end ADM.Quantum.TorusAtlas.Local
