import SliceFluxDeformEntry
import SliceFluxDeformMetric

/-! # Strong flux conservation on arbitrary smooth parallel pairs -/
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


variable {F G : ℝ → Data} {U V : Data}

theorem Velocity.subtract (hf : Velocity F U) (hg : Velocity G V) :
    Velocity (fun s => F s-G s) (U-V) := by
  intro L
  simpa only [map_sub] using (hf L).sub (hg L)

theorem Velocity.tilt (hf : Velocity F U) (T N : R) :
    Velocity (fun s : ℝ => gate (T+s • N) (F s))
      (gate T U - pencil (normal N) (F 0)) := by
  intro L
  have ht : Variation (fun s : ℝ => s • (1:R)) 1 := by
    simpa only [zero_add] using Variation.line 0 1
  have hp := (hf (L.comp (gate T))).sub (ht.mul (hf (L.comp (pencil (normal N)))))
  have hs (s : ℝ) (a : Data) : L (s • a) = s • L a := (L.restrictScalars ℝ).map_smul s a
  simpa only [LinearMap.comp_apply,gate_line,map_sub,hs,smul_mul_assoc,one_mul,_root_.zero_smul,zero_mul,add_zero]
    using hp

private theorem sum3_variation {A : I → ℝ → R} {a : I → R} (h : ∀ i, Variation (A i) (a i)) :
    Variation (fun s => ∑ i, A i s) (∑ i, a i) := by
  simpa only [Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

private theorem tensor_variation {A B : ℝ → Tensor R} {a b : Tensor R}
    (ha : ∀ i j, Variation (fun s => A s i j) (a i j))
    (hb : ∀ i j, Variation (fun s => B s i j) (b i j)) :
    Variation (fun s => pair (A s) (B s)) (pair a (B 0)+pair (A 0) b) := by
  simp only [pair,← Finset.sum_add_distrib]
  exact sum3_variation (fun i => sum3_variation (fun j => (ha i j).mul (hb i j)))

theorem Velocity.product (hf : Velocity F U) (hg : Velocity G V) :
    Variation (fun s => dot (F s) (G s)) (dot U (G 0) + dot (F 0) V) := by
  rw [velocity_iff] at hf hg
  simp only [dot]
  rw [add_add_add_comm]
  exact (tensor_variation (A:=fun s => (F s).1) (B:=fun s => (G s).1)
    (fun j k => hf (.E j k)) (fun j k => hg (.E j k))).add
    (tensor_variation (A:=fun s => (F s).2) (B:=fun s => (G s).2)
      (fun j k => hf (.B j k)) (fun j k => hg (.B j k)))

theorem Velocity.paired (hf : Velocity F U) (hg : Velocity G V) (T N : R) :
    HasDerivAt (fun s : ℝ => flux (T+s • N) (F s) (G s))
      (flux T U (G 0) + flux T (F 0) V - avg (dot (pencil (normal N) (F 0)) (G 0))) 0 := by
  have hd := ((hf.tilt T N).product hg).average
  simp only [dot_sub,_root_.zero_smul,add_zero,map_add,map_sub] at hd
  simp only [flux,density_gate]
  rw [add_sub_right_comm]
  exact hd

theorem flux_stationary (h : Spacelike T) (N : R)
    (hf : Velocity F (rate T N (F 0))) (hg : Velocity G (rate T N (G 0))) :
    HasDerivAt (fun s : ℝ => flux (T+s • N) (F s) (G s)) 0 0 := by
  have hd := hf.paired hg T N
  rw [metric_balance h,sub_self] at hd
  exact hd

#print axioms Velocity.product
#print axioms Velocity.paired
#print axioms flux_stationary
end ADM.Slice.GraphFlux
