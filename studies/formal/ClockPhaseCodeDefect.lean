import Formal.ClockPhaseCodeVisits
import Formal.ClockOnsetNoise

/-!
Phase errors below ε on each energy give a residual below
56ε after the 28 readings, simultaneously on every signed gap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial

theorem perturb {u v x y : ℂ} (l : ‖v‖ = 1) (p : ‖x‖ = 1)
    (g : ‖u-x‖ < ε) (h : ‖v-y‖ < ε) :
    ‖u*conj v - x*conj y‖ < 2*ε := by
  rw [show u*conj v - x*conj y = (u-x)*conj v + x*conj (v-y) by rw [map_sub]; ring]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj,l,p,mul_one,one_mul,two_mul]
  exact add_lt_add g h

theorem mismatch (h : Near a ε r) (i j k : Fin 28) :
    ‖rotation (a*(levels i-levels j)) (r k) - rotation (tone i-tone j) (tick k)‖ < 2*ε := by
  rw [mul_sub,Density.sub,Density.sub,← flip_time,← flip_time]
  exact perturb (mod_one _ _) (mod_one _ _) (h k i) (h k j)

theorem residue (h : Near a ε r) (i j : Fin 28) (d : i ≠ j) :
    ‖∑ k, rotation (a*(levels i-levels j)) (r k)‖ ≤ 56*ε := by
  calc
    _ = ‖∑ k, (rotation (a*(levels i-levels j)) (r k) -
          rotation (tone i-tone j) (tick k))‖ := by rw [sum_sub_distrib,fourier i j d,sub_zero]
    _ ≤ ∑ _ : Fin 28, 2*ε :=
      (norm_sum_le _ _).trans (sum_le_sum fun k _ => (mismatch h i j k).le)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring

theorem error (h : Near a ε r) {x : ℝ} (p : x ∈ beats a) (q : x ≠ 0) :
    ‖∑ k, rotation x (r k)‖ ≤ 56*ε := by
  rcases mem_union.mp ((mem_insert.mp p).resolve_left q) with e|e
  · obtain ⟨g,_,rfl⟩ := mem_image.mp e
    exact residue h _ _ (ne_of_gt (mem_filter.mp (mem_sdiff.mp g.property).1).2)
  obtain ⟨g,_,rfl⟩ := mem_image.mp e
  rw [← RCLike.norm_conj,map_sum]
  simp only [flip_time,neg_neg]
  exact residue h _ _ (ne_of_gt (mem_filter.mp (mem_sdiff.mp g.property).1).2)

end ClockNetwork.PhaseCode
