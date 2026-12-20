import Formal.ClockMixedReferenceIdle

/-!
An arbitrary factorization of the density matrix supplies the columns
of a purification. The idle register is traced over, never consulted
by the test. It will disappear in the compression.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

variable (D : Device H Y) (v : J → Y → ℂ) (h : D.σ = ∑ j, ray (v j))

include h in
theorem unit : weight (Function.uncurry v) = 1 := by
  have t := D.valid.normalized
  rw [h,Matrix.trace_sum] at t
  apply Complex.ofReal_injective
  simp only [weight,Fintype.sum_prod_type,Function.uncurry,Complex.ofReal_sum,
    Complex.ofReal_one]
  simpa only [trace_ray,weight,Complex.ofReal_sum] using t

def purification : Reference (J × Y) where
  law := idle J D.law
  herm := idle_sym _ D.herm
  state := Function.uncurry v
  normalized := unit D v h

def enlarged : Challenge.Reader H (J × Y) where
  r := purification D v h
  T := byLabel (shuffle J X Y) (fun _ => D.T)
  effect := byLabel_effect _ _ (fun _ => D.effect)
  conserve := idle_rule D.conserve J

theorem enlarged_yes (x : X → ℂ) :
    (enlarged D v h).yes x = D.yes (ray x) := by
  unfold Challenge.Reader.yes Device.yes
  change mean (byLabel (shuffle J X Y) (fun _ => D.T)) (product x (Function.uncurry v)) =
    probability _ _
  simp only [split_mean,h,tensor_right,sum_prob,tensor_ray,prob_ray]
  rfl

theorem mass (B : Bands D.law E) (i : I) :
    weight ((idle_bands J B).part i (purification D v h).state) =
      probability (B.part i) D.σ := by
  rw [h,sum_prob]
  change weight (fun z : J × Y => B.part i (v z.1) z.2) = _
  rw [weight,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [prob_ray,mean,← B.idem i (v j),B.herm,dot_self,Complex.ofReal_re]
  rfl

end ClockNetwork.MixedReference
