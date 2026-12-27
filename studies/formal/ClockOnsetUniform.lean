import Formal.ClockOnsetAnchor

/-!
Every complete clock measurement has the same average on a
signal with the given frequency support. The average keeps
only the constant coefficient.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past
variable {A Y : Type} [Fintype A] [Fintype Y] {a t z : ℝ}

variable (R : Rule levels a A)

omit [Fintype Y] in
theorem phase {x : ℝ} (h : x ∈ beats a) :
    ∑ i, (R.prob i:ℂ) * rotation x (R.time i) = if x = 0 then 1 else 0 := by
  by_cases d : x = 0
  · simp [d,rotation,← Complex.ofReal_sum,R.total]
  rw [if_neg d]
  have p (g : labels) : ∑ i, (R.prob i:ℂ) * rotation (gap a g) (R.time i) = 0 :=
    R.zero _ _ (ne_of_gt (mem_filter.mp (mem_sdiff.mp g.property).1).2)
  rcases mem_union.mp ((mem_insert.mp h).resolve_left d) with l|l
  · obtain ⟨g,_,rfl⟩ := mem_image.mp l
    exact p g
  obtain ⟨g,_,rfl⟩ := mem_image.mp l
  simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,map_zero]
    using congrArg (conj : ℂ → ℂ) (p g)

omit [Fintype Y] in
theorem dc (c : ℝ → ℂ) :
    ∑ i, (R.prob i:ℂ) * signal (beats a) id c (R.time i) = c 0 := by
  have h (x : ℝ) (d : x ∈ beats a) :
      ∑ i, (R.prob i:ℂ) * (c x * rotation x (R.time i)) =
        if x=0 then c x else 0 := by
    simp only [mul_left_comm (↑(R.prob _)) (c x),← mul_sum,phase R d,mul_ite,mul_one,mul_zero]
  simp only [signal,id_eq,mul_sum]
  rw [sum_comm,sum_congr rfl h]
  simp [beats,frequencies]

theorem common (S : Rule levels a Y) {f : ℝ → ℝ} (h : Limited (beats a) f) :
    ∑ i, R.prob i * f (R.time i) = ∑ i, S.prob i * f (S.time i) := by
  obtain ⟨c,q⟩ := h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,q,dc]

end Past

end ClockNetwork.Onset
