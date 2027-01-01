import SliceFluxDeformMetric
import SliceFluxDetect

/-! # Identification of the full smooth radiative dynamics, before differentiation -/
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


variable {a : Index → ℝ}

def forward (a : Index → ℝ) (i : Index) : ℝ :=
  (if i.2 then -1 else 1) * ν i * a (flipIndex i)

theorem Rapid.forward {a : Index → ℝ} (ha : Rapid a) : Rapid (forward a) := by
  intro n
  refine ((ha (n+1)).comp_injective flipIndex.injective).congr fun i => ?_
  have he : ν (flipIndex i) = ν i := rfl
  simp only [Function.comp_apply,GraphFlux.forward,he,abs_mul,abs_of_pos (ν_pos i),pow_succ]
  split <;> simp <;> ring

theorem S_flip (T : R) (i : Index) :
    S T (ν i) i.1.val.1 (offset i.2) = (if i.2 then (-1:ℝ) else 1) • osc T (flipIndex i) := by
  apply eval_ext
  intro x
  rcases i with ⟨m,b⟩
  cases b <;>
    simp [S_eval,osc,C_eval,arg,flipIndex,offset,ν,← sub_eq_add_neg,
      Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two]

theorem datum_flip (T : R) (i : Index) :
    datum T i.1 (offset i.2-π/2) =
      (if i.2 then (-1:ℝ) else 1) • wave T (flipIndex i) := by
  rw [datum,← S_shift]
  change times (mode i) (S T (ν i) i.1.val.1 (offset i.2)) = _
  rw [S_flip,wave_eq]
  apply Prod.ext <;> funext j k <;>
    simp only [times,field,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply] <;> apply smul_comm

theorem coefficient_evolve (h : Spacelike T) (F : Data) (i : Index) :
    coefficient T i (evolve h F) = forward (fun j => coefficient T j F) i := by
  have hv := evolve_flux h i.1 (offset i.2) F
  rw [datum_flip T i,flux_sym T F,← test_apply T F,map_smul,test_wave,smul_eq_mul] at hv
  rw [coefficient,LinearMap.smul_apply,test_apply,wave,hv,smul_eq_mul,forward,ν]
  ring

theorem evolve_skew (h : Spacelike T) (F G : Data) :
    flux T (evolve h F) G = -flux T F (evolve h G) := by
  rw [flux_sym T F,flux,flux,density_gate,density_gate,gate_evolve,gate_evolve,curl_skew]
  have hm : dot (-curlOp G) F = -dot (curlOp G) F := (left F).map_neg _
  rw [hm,map_neg,neg_neg,dot_sym]

theorem flux_ext (h : Spacelike T) {F G : Data} (he : ∀ D, flux T F D = flux T G D) :
    F = G := by
  have hz : flux T (F-G) (F-G) = 0 := by
    rw [← test_apply,map_sub,test_apply,test_apply,he,sub_self]
  have hn (x : Point) := detect h (vanish (density_nonneg h (F-G)) hz x)
  apply Prod.ext <;> funext i j <;> apply eval_ext <;> intro x
  · simpa [sub_eq_zero] using (hn x).1 i j
  · simpa [sub_eq_zero] using (hn x).2 i j

theorem evolve_build (h : Spacelike T) (ha : Rapid a) :
    evolve h (build T ha) = build T ha.forward := by
  apply flux_ext h
  intro G
  rw [evolve_skew]
  apply (flux_build T T ha (evolve h G)).neg.unique
  refine (flipIndex.hasSum_iff.mpr (flux_build T T ha.forward G)).congr_fun ?_
  intro i
  simp only [← test_apply,test_wave,coefficient_evolve]
  rcases i with ⟨m,b⟩
  cases b <;> simp [forward,flipIndex,ν] <;> ring

#print axioms coefficient_evolve
#print axioms flux_ext
#print axioms evolve_build
end ADM.Slice.GraphFlux
