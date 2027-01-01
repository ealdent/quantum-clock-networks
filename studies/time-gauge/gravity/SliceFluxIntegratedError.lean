import SliceFluxPathError
import SliceFluxDeformSegment

/-! # The mean value bound on a spacelike segment of deformations -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 350000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal.Fock (Core)
variable {U V : ℝ → R} {F G : ℝ → Data} {M : R} {A : Data}

theorem endpoint_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) (hd : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt f (g u) u) {r ε : ℝ}
    (hb : ∀ u ∈ Icc (0:ℝ) 1, ‖r • g u‖ < ε) :
    ‖r • (f 1 - f 0)‖ ≤ ε := by
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u uj => ((hd u uj).fun_const_smul r).hasDerivWithinAt) (fun u uj => (hb u uj).le)
    (convex_Icc (0:ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [sub_zero,norm_one,mul_one,smul_sub] using e

theorem sample_endpoint (T V : R) (F G : Data) (x : Core) (hs : Spacelike T)
    (hk : Spacelike (T + V)) {r ε : ℝ}
    (hd : ∀ u ∈ Icc (0:ℝ) 1, ‖r • sample (T + u • V)
      (tangentDensity (T + u • V) V (F + u • G) G) x‖ < ε) :
    ‖r • (sample (T+V) (F+G) x - sample T F x)‖ ≤ ε := by
  let f := fun u : ℝ => sample (T + u • V) (F + u • G) x
  let g := fun u : ℝ => sample (T + u • V)
    (tangentDensity (T + u • V) V (F + u • G) G) x
  have hh (u : ℝ) (u₁ : u ∈ Icc (0:ℝ) 1) : HasDerivAt f (g u) u :=
    (sample_at V F G x (hs.segment hk u₁))
  have ht := endpoint_le f g hh hd
  simp only [f,one_smul,_root_.zero_smul,add_zero] at ht
  exact ht

theorem integrated_error (hu : JetVariation U M) (hf : Rows F A) (h : Spacelike (U 0))
    (hv : JetVariation V 0) (hz : V 0 = 0) (hg : Vanishes G) (x : Core) :
    Tendsto (fun s : ℝ => s⁻¹ • (sample (U s + V s) (F s + G s) x - sample (U s) (F s) x))
      (𝓝 0) (𝓝 0) := by
  have hp : Spacelike (U 0 + V 0) := by rwa [hz,add_zero]
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [path_error hu hf h hv hz hg x (half_pos he),ProperNormal.jet_space h hu,
    ProperNormal.jet_space (U:=fun s => U s + V s) hp (hu.add hv)] with s hd hs hk
  rw [dist_zero_right]
  exact (sample_endpoint (U s) (V s) (F s) (G s) x hs hk hd).trans_lt (half_lt_self he)
#print axioms endpoint_le
#print axioms sample_endpoint
#print axioms integrated_error

end ADM.Slice.GraphFlux
