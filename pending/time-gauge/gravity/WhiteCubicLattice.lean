import WhiteCubicProjection
import DensityCovADMMomentum

/-! # Real Fourier smears on the full three-dimensional lattice -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

namespace Fourier
open DensityCov.Momentum (Label cosine sine)
open Classical

private def phase (k : Label) (x : Point) : ℝ := ∑ i, (k i:ℝ) * x i
private theorem ce (k : Label) (x : Point) : eval x (cosine k) = Real.cos (phase k x) := rfl
private theorem se (k : Label) (x : Point) : eval x (sine k) = Real.sin (phase k x) := rfl

theorem circle (k : Label) : cosine k * cosine k + sine k * sine k = 1 := by
  apply eval_ext
  intro x
  rw [map_add,map_mul,map_mul,map_one,ce,se,←sq,←sq,Real.cos_sq_add_sin_sq]

theorem cos_add (k l : Label) :
    cosine (k+l) = cosine k * cosine l - sine k * sine l := by
  apply eval_ext
  intro x
  simp [phase,ce,se,add_mul,Finset.sum_add_distrib,Real.cos_add]

theorem sin_add (k l : Label) :
    sine (k+l) = sine k * cosine l + cosine k * sine l := by
  apply eval_ext
  intro x
  simp [phase,ce,se,add_mul,Finset.sum_add_distrib,Real.sin_add]

private theorem cos_sub (k l : Label) :
    cosine (k-l) = cosine k * cosine l + sine k * sine l := by
  apply eval_ext
  intro x
  simp [phase,ce,se,sub_mul,Finset.sum_sub_distrib,Real.cos_sub]

private theorem sin_sub (k l : Label) :
    sine (k-l) = sine k * cosine l - cosine k * sine l := by
  apply eval_ext
  intro x
  simp [phase,ce,se,sub_mul,Finset.sum_sub_distrib,Real.sin_sub]

private theorem zero_mean {k : Label} (hk : k ≠ 0) :
    avg (cosine k) = 0 ∧ avg (sine k) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  have hn : (k i:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  let d : Point := (Real.pi / (k i:ℝ)) • axis i
  have hp (x : Point) : phase k (x+d) = phase k x + Real.pi := by
    simp [phase,d,axis,mul_add,Finset.sum_add_distrib,mul_ite,mul_div_cancel₀ _ hn]
  have e : TorusSpace.translate d (cosine k) = -cosine k := by
    apply eval_ext
    intro x
    rw [eval_translate,ce,hp,Real.cos_add_pi,map_neg,ce]
  have f : TorusSpace.translate d (sine k) = -sine k := by
    apply eval_ext
    intro x
    rw [eval_translate,se,hp,Real.sin_add_pi,map_neg,se]
  have he := avg_translate d (cosine k)
  have hf := avg_translate d (sine k)
  rw [e,map_neg] at he
  rw [f,map_neg] at hf
  constructor <;> linarith

def harmonic (k : Label) (s : Bool) : R := if s then sine k else cosine k

theorem orthogonal {k l : Label} (hk : 0 < k 0) (hl : 0 < l 0) (s t : Bool) :
    B (harmonic k s) (harmonic l t) = if k = l ∧ s = t then 1/2 else 0 := by
  have hn : k + l ≠ 0 := by
    intro e
    have h := congrFun e 0
    change k 0 + l 0 = 0 at h
    omega
  obtain ⟨hc,hs⟩ := zero_mean hn
  rw [cos_add,map_sub] at hc
  rw [sin_add,map_add] at hs
  by_cases h : k = l
  · subst l
    have t' := congrArg avg (circle k)
    rw [map_add,avg_one] at t'
    rw [mul_comm (sine k)] at hs
    have ea : avg (cosine k * cosine k) = 1/2 := by linarith
    have eb : avg (sine k * sine k) = 1/2 := by linarith
    have ec : avg (cosine k * sine k) = 0 := by linarith
    cases s <;> cases t <;> simp [B,harmonic,mul_comm (sine k) (cosine k),ea,eb,ec]
  · obtain ⟨fc,fs⟩ := zero_mean (sub_ne_zero.mpr h)
    rw [cos_sub,map_add] at fc
    rw [sin_sub,map_sub] at fs
    cases s <;> cases t <;> simp [B,harmonic,h] <;> linarith

#print axioms circle
#print axioms orthogonal
end Fourier
end ADM.Quantum.HalfFock.WhiteCubic
