import SliceFluxQuadrature

/-! # Recover every coefficient without using a second slice -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
abbrev Packet := Index →₀ ℝ

def trace (T : R) : Packet →ₗ[ℝ] Data := Finsupp.linearCombination ℝ (wave T)

def coefficient (T : R) (i : Index) : Data →ₗ[ℝ] ℝ :=
  (2:ℝ)⁻¹ • test T (wave T i)

theorem coefficient_wave (T : R) (i j : Index) :
    coefficient T i (wave T j) = if j=i then 1 else 0 := by
  rw [coefficient,LinearMap.smul_apply,smul_eq_mul,test_apply,wave_flux]
  split <;> norm_num

theorem coefficient_trace (T : R) (i : Index) (a : Packet) :
    coefficient T i (trace T a) = a i := by
  rw [trace,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  simp only [map_smul,coefficient_wave,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finsupp.mem_support_iff]
  split <;> simp_all

theorem trace_injective (T : R) : Function.Injective (trace T) := by
  intro a b h
  ext i
  exact (coefficient_trace T i a).symm.trans
    ((congrArg (coefficient T i) h).trans (coefficient_trace T i b))

theorem trace_pair (T : R) (a b : Packet) :
    flux T (trace T a) (trace T b) = 2 * (∑ i ∈ a.support, a i * b i) := by
  have hf (i : Index) : test T (trace T b) (wave T i) = 2 * b i := by
    have h := coefficient_trace T i b
    rw [coefficient,LinearMap.smul_apply,smul_eq_mul,test_apply,flux_sym] at h
    rw [test_apply]
    linarith only [h]
  change test T (trace T b) (Finsupp.linearCombination ℝ (wave T) a) = _
  rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,hf,mul_left_comm]

theorem flux_conserved (T U : R) (a b : Packet) :
    flux T (trace T a) (trace T b) = flux U (trace U a) (trace U b) := by
  rw [trace_pair,trace_pair]

#print axioms coefficient_wave
#print axioms coefficient_trace
#print axioms trace_injective
#print axioms trace_pair
#print axioms flux_conserved

end ADM.Slice.GraphFlux
