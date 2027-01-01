import LapsePairMeasure

/-! # Any two admissible normal advances have vanishing structure shift -/
noncomputable section
namespace ADM.LapseShell.Dual
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real
set_option maxRecDepth 3500
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} (P : Patch l m)
variable {d : Cap.Density Ω} {κ : ℝ}
theorem matched_swap (h : Matched l m u) : Matched m l u :=
  fun p q he => (h q p he.symm).symm

theorem OrderZero.swap (h : OrderZero u l m) : OrderZero u m l := by
  intro B hb
  obtain ⟨C,hc,he⟩ := h B hb
  refine ⟨C,hc,fun p q hp hq => ?_⟩
  rw [bracket,abs_sub_comm]
  exact he p q hp hq

/-- The two prescribed lapse functions must have zero structure
shift everywhere, including at a zero of either lapse. -/
theorem parallel {q : Cap.Ensemble Ω} (hx : u.ψ.val ≠ 0)
    (h : One.Acts u q) (hl : Contact u q.volume l κ) (hm : Contact u q.volume m κ)
    (ha : Matched l m u) (hk : κ ≠ 0) (hb : OrderZero u l m) (i : Fin 3) :
    l * chart.d i m - m * chart.d i l = 0 := by
  apply eval_ext
  intro x
  rw [map_zero]
  by_contra he
  by_cases hv : eval x l = 0
  · have hq : eval x m ≠ 0 := by
      intro hy
      simp [map_sub,map_mul,hv,hy] at he
    have hs : nonparallel m l i x := by
      rw [nonparallel,← neg_sub, map_neg,neg_ne_zero]
      exact he
    obtain ⟨Q⟩ := locate hs hq
    exact hx (zero Q h hm (matched_swap ha) hk (hb.swap.control Q))
  obtain ⟨Q⟩ := locate (show nonparallel l m i x from he) hv
  exact hx (zero Q h hl ha hk (hb.control Q))
#print axioms matched_swap
#print axioms OrderZero.swap
#print axioms parallel

end ADM.LapseShell.Dual
