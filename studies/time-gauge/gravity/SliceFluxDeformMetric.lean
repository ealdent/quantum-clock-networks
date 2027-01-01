import SliceFluxDeformTransport

/-! # Flux compatibility before quotienting the smooth tensor data -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum
open Quantum.LatticeTT (Lattice freq)
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


theorem grad_K (i j : I) (F : Data) : grad i (K j F) = K j (grad i F) := by
  have hm (k : I) : chart.d i (axisR j k) = 0 := by
    unfold axisR
    split <;> simp
  apply Prod.ext <;> funext a b <;> fin_cases a <;>
    simp [grad,dT,K,pencil_apply,cross,Derivation.leibniz,smul_eq_mul,hm]

theorem curl_skew (F G : Data) : avg (dot (-curlOp F) G) = avg (dot F (curlOp G)) := by
  rw [curl_pair,dot_sym F (curlOp G)]
  change _ = avg (left F (∑ i, grad i (K i G)))
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [grad_K,K,pencil_sym,dot_sym F]
  rfl

theorem flux_constant_rate (T N : R) (F G : Data) :
    HasDerivAt (fun s : ℝ => flux (T+s • N) F G)
      (-avg (dot (pencil (normal N) F) G)) 0 := by
  simpa only [flux,density_gate,dot_line,map_neg] using
    (Variation.line (dot (gate T F) G) (-dot (pencil (normal N) F) G)).average

theorem flux_affine (T N : R) (F U G V : Data) :
    HasDerivAt (fun s : ℝ => flux (T+s • N) (F+s • U) (G+s • V))
      (-avg (dot (pencil (normal N) F) G) + flux T U G + flux T F V) 0 := by
  have lin (T : R) (s : ℝ) (F U G : Data) :
      flux T (F+s • U) G = flux T F G + s * flux T U G := by
    simp only [← test_apply,map_add,map_smul,smul_eq_mul]
  have hr (T : R) (s : ℝ) :
      flux T (F+s • U) (G+s • V) =
        flux T F G + s * flux T U G + s * (flux T F V + s * flux T U V) := by
    rw [flux_sym,lin,flux_sym T G,flux_sym T V,lin,lin]
  have id := hasDerivAt_id' (0:ℝ)
  have h := ((flux_constant_rate T N F G).add (id.mul (flux_constant_rate T N U G))).add
    (id.mul ((flux_constant_rate T N F V).add (id.mul (flux_constant_rate T N U V))))
  simp_rw [hr]
  simpa only [Pi.add_apply,Pi.mul_apply,zero_smul,add_zero,zero_mul,one_mul] using h

theorem metric_balance (h : Spacelike T) (N : R) (F G : Data) :
    flux T (rate T N F) G + flux T F (rate T N G) =
      avg (dot (pencil (normal N) F) G) := by
  rw [rate_eq h,rate_eq h]
  have hu := flux_product h N F G
  have hv : flux T (evolve h (N • F)) G = -flux T F (N • evolve h G) := by
    rw [flux_sym T F,flux,flux,density_gate,density_gate,gate_evolve,map_smul,gate_evolve,
      curl_skew,dot_scale,dot_scale,dot_sym F]
    have e : dot (-curlOp G) F = -dot (curlOp G) F :=
      (left F).map_neg _
    rw [e,mul_neg N (dot (curlOp G) F),map_neg,neg_neg]
  linarith only [hu,hv]

/-- Both parallel first jets preserve the polarized positive flux even
when neither input belongs to the radiative range. -/
theorem parallel_flux (h : Spacelike T) (N : R) (F G : Data) :
    HasDerivAt (fun s : ℝ => flux (T+s • N)
      (F+s • rate T N F) (G+s • rate T N G)) 0 0 := by
  have hv := flux_affine T N F (rate T N F) G (rate T N G)
  rw [add_assoc,metric_balance h,neg_add_cancel] at hv
  exact hv

#print axioms curl_skew
#print axioms flux_affine
#print axioms metric_balance
#print axioms parallel_flux
end ADM.Slice.GraphFlux
