import SliceFluxBuild

/-! # The reconstructed field against every detector, also with a different flux weight -/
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
variable {a : Index → ℝ}

theorem test_tensor (T : R) (h : Rapid a) (G : Tensor R)
    (A : Index → Tensor ℝ) (ha : ∀ i j k, |A i j k| ≤ 2) :
    HasSum (fun i => avg (pair G (a i • field (A i) (osc T i))))
      (avg (pair G (fun j k => series T (h.bound (fun i => ha i j k))))) := by
  simp only [pair,map_sum,Pi.smul_apply,field,smul_smul]
  apply hasSum_sum
  intro j _
  exact hasSum_sum fun k _ => series_test T (h.bound (fun i => ha i j k)) (G j k)

theorem test_series (T : R) (h : Rapid a) (G : Data) :
    HasSum (fun i => avg (dot G (a i • wave T i))) (avg (dot G (build T h))) := by
  simp only [dot,wave_eq,times,Prod.smul_fst,Prod.smul_snd,map_add,build]
  exact (test_tensor T h G.1 (fun i => (mode i).1) (fun i j k => (mode_bound i j k).1)).add
    (test_tensor T h G.2 (fun i => (mode i).2) (fun i j k => (mode_bound i j k).2))

theorem flux_build (U T : R) (h : Rapid a) (G : Data) :
    HasSum (fun i => a i * flux U (wave T i) G) (flux U (build T h) G) := by
  have he (F : Data) : flux U F G = avg (dot (gate U G) F) := by
    rw [flux_sym,flux,density_gate]
  have hu := test_series T h (gate U G)
  simp only [← he,← test_apply,map_smul,smul_eq_mul] at hu
  exact hu

#print axioms test_tensor
#print axioms test_series
#print axioms flux_build

end ADM.Slice.GraphFlux
