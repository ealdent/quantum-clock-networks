import GowdyVolumeConcentrationRotor
import GowdyVolumeKernel

/-! # Quantitative approximation by a single phase at two momentum offsets -/
noncomputable section
namespace ADM.Gowdy.VolumeConcentration
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeInfluence VolumePhase
open scoped InnerProductSpace ComplexConjugate
variable {s t h : ℝ}

open VolumeSharp VolumeGram VolumeKernel
open Weyl (phase)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : Model E) (v : E) {H ε p q : ℝ}

def error (s t p ε H : ℝ) : ℝ := 2 * |t| * |p| * (ε + |p| / s * H)

omit [CompleteSpace E] in
theorem phase_inner (v : E) (hv : ‖v‖ = 1) (p q d : ℝ) :
    ⟪phase (p*d) • v, phase (q*d) • v⟫_ℂ = phase ((q-p)*d) := by
  rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
  simp only [one_pow,map_one,mul_one,show ∀ x, conj (phase x) = phase (-x)
    from Weyl.phase_star,← Weyl.phase_add]
  congr 1
  ring

theorem two_offsets (hs : 0 < s) (hp : -s/2 ≤ p) (hq : -s/2 ≤ q)
    (hv : ‖v‖ = 1) (he : ∀ r ∈ uIcc 0 t, residual A v s r ≤ ε)
    (hH : ∀ r ∈ uIcc 0 t, μ A v s r ≤ H) :
    ‖⟪U A (s+p) 0 t v,U A (s+q) 0 t v⟫_ℂ - phase ((q-p) * action A v s t)‖ ≤
      error s t p ε H + error s t q ε H := by
  have hu : ‖U A s 0 t v‖ = 1 := by rw [LinearIsometryEquiv.norm_map,hv]
  rw [← phase_inner _ hu p q]
  refine (pair_difference ?_ ?_).trans (add_le_add
    (concentration A v hs hp hv he hH) (concentration A v hs hq hv he hH))
  · rw [LinearIsometryEquiv.norm_map,hv]
  · rw [norm_smul,Weyl.phase_norm,hu,one_mul]

theorem error_tendsto {N e : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝 0)) (t p H : ℝ) :
    Tendsto (fun i => error (N i) t p (e i) H) atTop (𝓝 0) := by
  have ht := tendsto_const_nhds (x := |p|) |>.div_atTop hN
  simpa only [zero_mul,mul_zero,add_zero] using
    (tendsto_const_nhds (x := 2 * |t| * |p|)).mul
      (he.add (ht.mul (tendsto_const_nhds (x := H))))

#print axioms error
#print axioms phase_inner
#print axioms two_offsets
#print axioms error_tendsto

end ADM.Gowdy.VolumeConcentration
