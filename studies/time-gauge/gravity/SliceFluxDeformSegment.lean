import SliceFluxDeformPair
import SliceFluxDeformKernel
import SliceFluxDeformBuild

/-! # Straight spacelike graph segments and their parallel curves -/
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


variable {N : R} {F G : ℝ → Data}

theorem Spacelike.segment (h : Spacelike T) (k : Spacelike (T+N))
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Spacelike (T+s • N) := by
  intro x
  calc
    _ ≤ (1-s) * eval x (mag (normal T)) + s * eval x (mag (normal (T+N))) := by
      simp only [mag,normal,map_sum,map_pow,map_add,Derivation.map_smul,map_smul,
        smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
        (sq_nonneg (eval x (chart.d i N)))]
    _ < 1 := by
      by_cases he : s = 0
      · simpa [he] using h x
      have h₁ := mul_le_mul_of_nonneg_left (h x).le (sub_nonneg.mpr hs.2)
      have h₂ := mul_lt_mul_of_pos_left (k x) (lt_of_le_of_ne hs.1 (Ne.symm he))
      linarith only [h₁,h₂]

theorem rate_sub (h : Spacelike T) (N : R) (F G : Data) :
    rate T N (F-G) = rate T N F - rate T N G := by
  rw [rate_eq h,rate_eq h,rate_eq h]
  have he : evolve h (F-G) = evolve h F - evolve h G := by
    apply gate_injective h
    have hc := curl_line F G (-1)
    have hneg (D : Data) : (-1:ℝ) • D = -D := neg_one_smul ℝ D
    simp only [hneg,← sub_eq_add_neg] at hc
    rw [gate_evolve h,hc,map_sub,gate_evolve h,gate_evolve h]
    abel
  rw [he]
  exact smul_sub N (evolve h F) (evolve h G)

def ParallelOn (T N : R) (F : ℝ → Data) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, Velocity (fun s => F (t+s)) (rate (T+t • N) N (F t))

theorem ParallelOn.sub (hf : ParallelOn T N F) (hg : ParallelOn T N G)
    (h : Spacelike T) (k : Spacelike (T+N)) : ParallelOn T N (fun s => F s-G s) := by
  intro t ht
  rw [rate_sub (h.segment k ht)]
  exact (hf t ht).subtract (hg t ht)

theorem parallel_build {a : Index → ℝ} (h : Spacelike T) (k : Spacelike (T+N))
    (ha : Rapid a) : ParallelOn T N (fun s => build (T+s • N) ha) := by
  intro t ht
  simpa only [add_smul,add_assoc] using build_velocity (h.segment k ht) N ha

private theorem segment_const (f : ℝ → ℝ)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun r => f (t+r)) 0 0)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = f 0 := by
  have hv (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 x := by
    have hh : HasDerivAt (fun r => f (x+r)) 0 (x-x) := by simpa using hd x hx
    have he (y : ℝ) : x + (y-x) = y := by ring
    simpa only [Function.comp_def,he,zero_mul] using hh.comp (h:=fun y => y-x) x
      ((hasDerivAt_id' x).sub_const x)
  rcases ht.1.eq_or_lt with he|hlt
  · exact congrArg f he.symm
  have ht' (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) := hv u ⟨hu.1,hu.2.trans ht.2⟩
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope f hlt
    (fun u hu => (ht' u hu).continuousAt.continuousWithinAt)
    (fun u hu => (ht' u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
  rw [(ht' u (Ioo_subset_Icc_self hu)).deriv] at he
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

theorem ParallelOn.pair (hf : ParallelOn T N F) (hg : ParallelOn T N G)
    (h : Spacelike T) (k : Spacelike (T+N)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    flux (T+t • N) (F t) (G t) = flux T (F 0) (G 0) := by
  have hp (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :=
    flux_stationary (F:=fun s => F (r+s)) (G:=fun s => G (r+s))
      (h.segment k hr) N (by simpa using hf r hr) (by simpa using hg r hr)
  simpa only [_root_.zero_smul,add_zero] using
    segment_const (fun s => flux (T+s • N) (F s) (G s))
      (fun r hr => by simpa only [add_smul,add_assoc] using hp r hr) t ht

theorem ParallelOn.read (hf : ParallelOn T N F)
    (h : Spacelike T) (k : Spacelike (T+N)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : Index) :
    coefficient (T+t • N) i (F t) = coefficient T i (F 0) := by
  simpa only [_root_.zero_smul,add_zero] using
    segment_const (fun s => coefficient (T+s • N) i (F s))
      (fun r hr => by simpa only [add_smul,add_assoc,add_zero,sub_self,map_zero] using
        (hf r hr).coefficient (h.segment k hr) N i) t ht

#print axioms Spacelike.segment
#print axioms parallel_build
#print axioms ParallelOn.pair
#print axioms ParallelOn.read
end ADM.Slice.GraphFlux
