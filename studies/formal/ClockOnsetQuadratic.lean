import Formal.ClockOnsetModes

/-!
A fixed observable on a conditional clock orbit has only
pairwise difference frequencies. Keep all cross terms, even when
the eigenspaces are degenerate and the two inputs differ.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Selection Stationary
open scoped ComplexConjugate
variable {X I : Type} [Fintype X] [Fintype I] {Λ : Finset ℝ}
variable {K P : Operator X} {E : I → ℝ} (B : Bands K E)

def vector (ν : I → ℝ) (v : I → X → ℂ) (t : ℝ) :=
  ∑ i, rotation (ν i) t • v i

theorem expansion (P : Operator X) (ν : I → ℝ) (v : I → X → ℂ) (t : ℝ) :
    dot (vector ν v t) (P (vector ν v t)) =
      ∑ i, ∑ j, dot (v i) (P (v j)) * rotation (ν j - ν i) t := by
  unfold vector
  rw [dot_sum_left]
  simp only [map_sum,map_smul,dot_sum_r,dot_scale_l,dot_scale_r,
    flip_time,Density.sub]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem real_form (s : SymmetricOp P) (u : X → ℂ) :
    (mean P u:ℂ) = dot u (P u) := by
  apply Complex.conj_eq_iff_re.mp
  rw [dual,← s]

theorem quadratic (s : SymmetricOp P) (ν : I → ℝ) (v : I → X → ℂ)
    (h : ∀ i j, ν j - ν i ∈ Λ) :
    Modes Λ (fun t => (mean P (vector ν v t):ℂ)) := by
  simp_rw [real_form s,expansion]
  refine Modes.total univ (fun i t => ∑ j, dot (v i) (P (v j)) * rotation (ν j-ν i) t) ?_
  intro i _
  exact Modes.total univ (fun j t => dot (v i) (P (v j)) * rotation (ν j-ν i) t)
    fun j _ => Modes.single _ (h i j)

theorem orbit (s : SymmetricOp P) (u : X → ℂ) (a b : ℝ)
    (h : ∀ i j, a*(E i-E j) ∈ Λ) :
    Modes Λ (fun t => (mean P (flow B a b t u):ℂ)) := by
  simp only [Stationary.flow,LinearMap.sum_apply,LinearMap.smul_apply]
  refine quadratic s (fun i => -(b+a*E i)) (fun i => B.part i u) ?_
  intro i j
  convert h i j using 1
  ring

end ClockNetwork.Onset
