import HalfProbeDelta
import WeightOrderGeometry

/-! # Arbitrarily high order probes in the zero dilation weight

A derivative of the logarithmic volume gradient supplies the leading
jet of an infinitesimal spatial transformation with coefficient one.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight Algebraic
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1030000

private theorem by_parts (a b : R) :
    avg (a * chart.d 0 b) = -avg (chart.d 0 a * b) := by
  have h := stokes 0 (a*b)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,mul_comm b] at h
  exact eq_neg_of_add_eq_zero_left h

theorem top_pure_d {a : L} {d : ℝ} (h : Pure a d) : Pure (region.space.d 0 a) d := by
  rw [pure_iff]
  intro z f
  rw [Region.velocity_space,Region.read_space,by_parts,by_parts,pure_iff.mp h z,mul_neg]

theorem top_trace_pure : Pure traceLabel 0 := by
  have e : Pure metric.w (-3/2) := by
    rw [pure_iff]
    intro z f
    rw [inverse_rate,mul_smul_comm,map_smul,smul_eq_mul]
  rw [traceLabel,show (0 : ℝ) = -3/2 + 3/2 by ring]
  exact e.mul (top_pure_d pure_volume)

def Principal (k : ℕ) (F : R → R) : Prop :=
  ∀ t, (delta t)^[k+1] F = 0 ∧
    ∀ u, (delta t)^[k] F u = (k.factorial : ℝ) • (chart.d 0 t ^ k * u)

theorem Principal.d {k : ℕ} {F : R → R} (h : Principal k F) :
    Principal (k+1) (fun u => chart.d 0 (F u)) := by
  intro t
  obtain ⟨a,b⟩ := h t
  exact ⟨top_d_zero t F (k+1) 0 a,fun u => top_d_lead t F k u 0 a b⟩

theorem principal_one (b : R) :
    Principal 1 (fun u => u*b + chart.d 0 u) := by
  intro t
  have h (u : R) : (delta t)^[1] (fun x => x*b + chart.d 0 x) u = chart.d 0 t * u := by
    simp only [Function.iterate_one,delta,Derivation.leibniz,smul_eq_mul]
    ring
  constructor
  · funext u
    rw [top_succ,h,h,Pi.zero_apply]
    ring
  · intro u
    rw [h,Nat.factorial_one,Nat.cast_one,one_smul,pow_one]

theorem principal_trace (z : Q) : Principal 2 (jet traceLabel z) := by
  have e : jet traceLabel z = fun u => chart.d 0 (u * logGrad z + chart.d 0 u) :=
    funext fun u => logGrad_shift u z
  rw [e]
  exact (principal_one (logGrad z)).d

theorem principal_probe (K : ℕ) (hK : 2 ≤ K) :
    ∃ a : L, Pure a 0 ∧ ∀ z, Principal K (jet a z) := by
  induction K, hK using Nat.le_induction with
  | base => exact ⟨traceLabel,top_trace_pure,principal_trace⟩
  | succ k _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    refine ⟨region.space.d 0 a,top_pure_d ha,fun z => ?_⟩
    have e : jet (region.space.d 0 a) z = fun u => chart.d 0 (jet a z u) :=
      funext fun _ => Region.velocity_space _ _ _ _ _
    rw [e]
    exact (ea z).d

theorem probe (K : ℕ) (hK : 2 ≤ K) :
    ∃ a : L, Pure a 0 ∧ ∀ (t : R) (z : Q) (u : R),
      (delta t)^[K] (jet a z) u = (K.factorial : ℝ) • (chart.d 0 t ^ K * u) := by
  obtain ⟨a,h,p⟩ := principal_probe K hK
  exact ⟨a,h,fun t z => (p z t).2⟩

#print axioms top_pure_d
#print axioms top_trace_pure
#print axioms principal_trace
#print axioms principal_probe
#print axioms probe
end ADM.Quantum.Half.Dual
