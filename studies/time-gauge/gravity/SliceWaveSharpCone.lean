import SliceWaveSharpLattice

/-! # Exact locality after resumming the two transverse momenta -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open LocalAction.Torus (chord chord_gt_iff)
variable {δ t : ℝ} {x y : X}

abbrev Plane := Fin 2 → ℤ

def cut (i : Fin 3) : (Plane × ℤ) ≃ Momentum :=
  (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => ℤ) i)

theorem cut_here (i : Fin 3) (p : Plane) (n : ℤ) : cut i (p,n) i = n :=
  Fin.insertNth_apply_same (α:=fun _ => ℤ) i n p

theorem cut_else (i : Fin 3) (p : Plane) (n : ℤ) (j : Fin 2) :
    cut i (p,n) (i.succAbove j) = p j :=
  Fin.insertNth_apply_succAbove (α:=fun _ => ℤ) i n p j

theorem cut_sum (hd : 0 < δ) (hu : δ ≤ 1) (i : Fin 3) (p : Plane)
    (h : δ + |t|/2 < |Real.sin (x i/2)|) :
    HasSum (fun n => kernel δ t x (cut i (p,n))) 0 := by
  let M := 1 + ∑ j, (p j : ℝ)^2
  let b := ∑ j, (p j : ℝ) * x (i.succAbove j)
  have hm : 0 < M := by unfold M; positivity
  have hz := (causal_line hd hu hm h).mul_right (phase b * (sizes δ p:ℂ))
  rw [zero_mul] at hz
  refine hz.congr_fun fun n => ?_
  have hw : freq (cut i (p,n)) = lineFreq M n := by
    rw [freq,Fin.sum_univ_succAbove _ i,cut_here]
    simp only [cut_else,lineFreq,M]
    congr 1
    ring
  have hb : angle (cut i (p,n)) x = n*x i + b := by
    rw [angle,Fin.sum_univ_succAbove _ i,cut_here]
    simp only [cut_else,b]
  have hs : sizes δ (cut i (p,n)) = weight δ n * sizes δ p := by
    rw [sizes,Fin.prod_univ_succAbove _ i,cut_here]
    simp only [cut_else,sizes]
  rw [kernel,hw,hb,hs,phase_add,Complex.ofReal_mul]
  ring

/-- For an interval of half-width δ in each coordinate, the commutator
    kernel vanishes whenever one half-chord exceeds δ+|t|/2. -/
theorem cone_zero (hd : 0 < δ) (hu : δ ≤ 1)
    (h : δ + |t|/2 < chord x y) : HasSum (kernel δ t (x-y)) 0 := by
  obtain ⟨i,hi⟩ := chord_gt_iff.mp h
  have hs := (cut i).summable_iff.mpr (kernel_sum hd hu t (x-y))
  rw [← (cut i).hasSum_iff]
  refine hs.hasSum_iff.mpr ?_
  rw [hs.tsum_prod]
  refine (tsum_congr (g:=fun _ : Plane => (0:ℂ)) ?_).trans tsum_zero
  intro p
  exact (cut_sum (x:=x-y) hd hu i p hi).tsum_eq

#print axioms cut_sum
#print axioms cone_zero
end ADM.Slice.WaveSharp
