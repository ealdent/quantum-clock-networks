import TensorCubicEdgeTraces

/-! # An exact split into local endpoint terms and an oscillatory remainder -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Edge
open Scan
variable {r : ℝ}

def weighted (T : Triple) (b : ℕ → ℂ) :=
  b 0 + T.sum * b 1 + T.pairs * b 2 + T.prod * b 3

def rest (s t c : ℝ) (f : ℝ → ℂ) (n : ℕ) (T : Triple) :=
  weighted T (fun j => test s t c T.sum (channel c f n j))

def boundary (c : ℝ) (f : ℝ → ℂ) (n : ℕ) (T : Triple) (r : ℝ) :=
  weighted T (fun j => height c f n j r) * oscillation c T.sum r

def tracePart (c : ℝ) (f : ℝ → ℂ) (n : ℕ) (T : Triple) (r : ℝ) :=
  ∑ j ∈ Finset.range n, boundary c f j T r / (T.sum:ℂ)^(j+1)

def remainder (s t c : ℝ) (f : ℝ → ℂ) (n : ℕ) (T : Triple) :=
  rest s t c f n T / (T.sum:ℂ)^n

theorem rest_zero (s t c : ℝ) (f : ℝ → ℂ) (T : Triple) :
    rest s t c f 0 T = contribution s t c f T := rfl

theorem rest_step (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s t : ℝ) (n : ℕ) (T : Triple) :
    rest s t c f n T * T.sum =
      boundary c f n T t - boundary c f n T s + rest s t c f (n+1) T := by
  have hb (j : ℕ) : test s t c T.sum (channel c f n j) * T.sum =
      height c f n j t * oscillation c T.sum t - height c f n j s * oscillation c T.sum s +
      test s t c T.sum (channel c f (n+1) j) := by
    rw [recursion (channel_smooth hf hc n j)]
    simp only [channel,Function.iterate_succ_apply',ends,height]
  simp only [rest,boundary,weighted]
  linear_combination hb 0 + (T.sum:ℂ) * hb 1 + (T.pairs:ℂ) * hb 2 + (T.prod:ℂ) * hb 3

theorem expand (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s t : ℝ) (n : ℕ) (T : Triple) :
    contribution s t c f T =
      tracePart c f n T t - tracePart c f n T s + remainder s t c f n T := by
  induction n with
  | zero => simp [tracePart,remainder,rest_zero]
  | succ n ih =>
    simp only [tracePart,Finset.sum_range_succ,remainder] at ih ⊢
    have he : rest s t c f n T / (T.sum:ℂ)^n =
        (boundary c f n T t - boundary c f n T s + rest s t c f (n+1) T) / (T.sum:ℂ)^(n+1) := by
      rw [← rest_step hf hc,pow_succ]
      have h := T.ne
      field_simp
    rw [ih,he,add_div,sub_div]
    abel

theorem trace_zero {n : ℕ} (h : Silent f r n) (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (T : Triple) :
    tracePart c f n T r = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [boundary,weighted,height_zero h hf hc (Finset.mem_range.mp hj)]

#print axioms rest_step
#print axioms expand
#print axioms trace_zero

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
