import LapseFirstSplit
import HalfLapseDyadic

/-! # A lapse rescaling with a certified metric derivative -/
noncomputable section
namespace ADM.LapseShell.Dressing
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Wheeler MovingGauge.Horizontal.Kinetic.Bounded

/-- Besides its spatial transformation, record the response to an arbitrary
metric variation. The sign refers to the weight of the external lapse. -/
structure Law (F : L) (w : ℝ) : Prop where
  density : Half.DensityFactor F w
  pos : Positive F
  diff : ∀ z x h, atQ z x metric.v * dotQ z x h F =
    -w * atQ z x F * dotQ z x h metric.v

variable {F G : L} {w r : ℝ}

theorem vol : Law metric.v (-1) := by
  refine ⟨Half.volume_density,Cap.positive_v,?_⟩
  intro z x h
  ring

theorem Law.mul (f : Law F w) (g : Law G r) : Law (F*G) (w+r) := by
  refine ⟨f.density.mul g.density,fun z x => ?_,fun z x h => ?_⟩
  · rw [map_mul]
    exact mul_pos (f.pos z x) (g.pos z x)
  · rw [map_mul,MovingGauge.Horizontal.Kinetic.Bounded.dot_mul]
    linear_combination (atQ z x G) * (f.diff z x h) + (atQ z x F) * (g.diff z x h)

theorem unit : Law 1 0 := by
  refine ⟨Half.constant_density,fun z x => ?_,fun z x h => ?_⟩
  · rw [map_one]; exact zero_lt_one
  · rw [dot_one]; ring

theorem Law.pow (f : Law F w) (k : ℕ) : Law (F^k) ((k:ℝ)*w) := by
  induction k with
  | zero => simpa using unit
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul f

theorem Law.inv (f : Law F w) : Law (MovingGauge.Horizontal.Kinetic.Bounded.reciprocal F f.pos) (-w) := by
  refine ⟨?_,fun z x => ?_,fun z x h => ?_⟩
  · rw [MovingGauge.Horizontal.Kinetic.Bounded.reciprocal,show -w = ((2:ℕ):ℝ) * (-w/2) by push_cast; ring]
    exact (f.density.invRoot f.pos).pow 2
  · rw [at_reciprocal]
    exact inv_pos.mpr (f.pos _ _)
  · rw [at_reciprocal,dot_reciprocal]
    have h0 := (f.pos z x).ne'
    field_simp
    linear_combination -f.diff z x h

theorem Law.sqrt (f : Law F w) : ∃ G : L, Law G (w/2) ∧ G^2 = F := by
  obtain ⟨T,d,p,e⟩ := f.density.sqrt f.pos
  refine ⟨T,⟨d,p,fun z x h => ?_⟩,e⟩
  have he := f.diff z x h
  rw [← e,pow_two,MovingGauge.Horizontal.Kinetic.Bounded.dot_mul,map_mul] at he
  have hp : 0 < atQ z x T := p z x
  apply mul_left_cancel₀ (show (2:ℝ) * atQ z x T ≠ 0 by positivity)
  linear_combination he

theorem Law.dyadic (f : Law F w) (k n : ℕ) :
    ∃ G : L, Law G ((k:ℝ)*w / 2^n) ∧ G^(2^n:ℕ) = F^k := by
  induction n with
  | zero => exact ⟨F^k,by simpa using f.pow k,by simp⟩
  | succ n ih =>
    obtain ⟨T,hT,e⟩ := ih
    obtain ⟨G,hg,h⟩ := hT.sqrt
    refine ⟨G,?_,?_⟩
    · rw [show (k:ℝ)*w / 2^(n+1) = k*w / 2^n / 2 by rw [pow_succ]; ring]
      exact hg
    · rw [pow_succ',pow_mul,h,e]

#print axioms vol
#print axioms Law.mul
#print axioms unit
#print axioms Law.pow
#print axioms Law.inv
#print axioms Law.sqrt
#print axioms Law.dyadic

end ADM.LapseShell.Dressing
