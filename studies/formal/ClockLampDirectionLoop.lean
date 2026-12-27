import Formal.ClockLampDirectionLine

/-!
Three spectral lines form a closed cycle. The product is
independent of the origin. It is nonzero and purely imaginary,
so reversing the real parameter changes its sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

def triangle (c : Edge → ℂ) := c (0,1) * c (1,3) * c (3,0)

theorem around (z : Fin 5 → ℂ) (m : ∀ i, Complex.normSq (z i) = 1) :
    z 0 * conj (z 1) * (z 1 * conj (z 3)) * (z 3 * conj (z 0)) = 1 := by
  rw [show z 0 * conj (z 1) * (z 1 * conj (z 3)) * (z 3 * conj (z 0)) =
    (z 0 * conj (z 0)) * (z 1 * conj (z 1)) * (z 3 * conj (z 3)) by ring,
    unit_pair (m 0),unit_pair (m 1),unit_pair (m 3),one_mul,one_mul]

theorem anti (o : Setting α β) :
    conj (triangle (line α β)) = -triangle (line α β) := by
  have j := around (fun i => conj (tag α β i)) (fun i => by
    rw [Complex.normSq_conj]; exact unit o i)
  simp only [starRingEnd_self_apply] at j
  rw [triangle,map_mul,map_mul,conjugate o,conjugate o,conjugate o]
  linear_combination -(line α β (0,1) * line α β (1,3) * line α β (3,0)) * j

theorem survives (o : Setting α β) : triangle (line α β) ≠ 0 := by
  obtain ⟨f,g,b⟩ := distinct o
  have x : tag α β 0 = α := by simp [tag,mask,idx2,Compressed.row2]
  have y : tag α β 1 = β := by simp [tag,mask,idx2,Compressed.row2]
  have z : tag α β 3 = 1 := by simp [tag,mask,idx2,Compressed.row2]
  exact mul_ne_zero (mul_ne_zero (nonzero o (by rwa [x,y])) (nonzero o (by rwa [y,z])))
    (nonzero o (by rw [z,x];exact f.symm))

theorem imaginary (o : Setting α β) : (triangle (line α β)).re = 0 ∧
    (triangle (line α β)).im ≠ 0 := by
  have h := congrArg Complex.re (anti o)
  rw [Complex.conj_re,Complex.neg_re] at h
  have l : (triangle (line α β)).re = 0 := by linarith
  exact ⟨l,fun g => survives o (Complex.ext l g)⟩

end ClockNetwork.LampDirection
