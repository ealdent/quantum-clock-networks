import Formal.ClockLampOrbitVisit

/-!
Every nonconstant Fourier moment is small. The bound is
independent of the number of ideal phase rows.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past
variable {A B : Type} [Fintype A] [Fintype B] {a ε z : ℝ} {p : Pattern A (Fin 28)} {r : A → ℝ}
variable (c : p.Complete) (d : Close p a ε r)
include c d

theorem difference (i j : Fin 28) (n : i ≠ j) :
    ‖p.toDraw.avg (fun k => rotation (a*(levels i-levels j)) (r k))‖ ≤ 2*ε := by
  have u : p.corr j i = 0 := c j i n.symm
  rw [← sub_zero (p.toDraw.avg _),← u,Pattern.corr]
  have m (x y : A → ℂ) : p.toDraw.avg x - p.toDraw.avg y = p.toDraw.avg (fun k => x k - y k) := by
    simp [Draw.avg,mul_sub,sum_sub_distrib]
  rw [m]
  apply weighted
  intro k
  rw [character]
  exact (perturb (mod_one _ _) (by simp [Complex.norm_def,p.unit]) (d k j) (d k i)).le

theorem defect {x : ℝ} (h : x ∈ beats a) (b : x ≠ 0) :
    ‖p.toDraw.avg (fun k => rotation x (r k))‖ ≤ 2*ε := by
  rcases mem_union.mp ((mem_insert.mp h).resolve_left b) with m|m
  · obtain ⟨g,_,rfl⟩ := mem_image.mp m
    exact difference c d _ _ (ne_of_gt (mem_filter.mp (mem_sdiff.mp g.property).1).2)
  obtain ⟨g,_,rfl⟩ := mem_image.mp m
  rw [← RCLike.norm_conj,← Draw.star]
  simp only [flip_time,neg_neg]
  exact difference c d _ _ (ne_of_gt (mem_filter.mp (mem_sdiff.mp g.property).1).2)

end ClockNetwork.LampOrbit
