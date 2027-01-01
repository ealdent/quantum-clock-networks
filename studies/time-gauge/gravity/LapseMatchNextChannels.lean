import LapseMatchNextMetric
import LapseMatchNextScore

/-! # Pairing data of the three-channel example imply both tested laws

This file checks the implication from individual Gram data. Realization
of those data by the random Fourier law and the dense symmetric domain
is the analytic construction in LapseMatchNext.md.
-/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


namespace Example
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)}
  {l m : R} {d : Cap.Ensemble Ω} {κ β γ B : ℝ}

def term (d : Cap.Ensemble Ω) (β : ℝ) (l m p q : R) (z : Ω) :=
  avg (carrier (d.metricAt z) (β/2) l p (d.A z p) *
       carrier (d.metricAt z) (β/2) m q (d.A z q))

/-- The three channels are mutually orthogonal. At fixed lapse n their
inputs are respectively n*p, separated derivatives, and the carrier.
The symbols γ and B are the mean charge and the common Gram coefficient. -/
structure Channels (u : Study R (Torus.State μ F)) (d : Cap.Ensemble Ω)
    (κ β γ B : ℝ) where
  score : R → Torus.State μ F
  aux : R → R → Torus.State μ F
  lift : R → R → Torus.State μ F
  hit : ∀ n p, u.hit n p = score (n*p) + aux n p + lift n p
  score_aux : ∀ f n p, realPair (score f) (aux n p) = 0
  score_lift : ∀ f n p, realPair (score f) (lift n p) = 0
  aux_lift : ∀ l m p q, realPair (aux l p) (lift m q) = 0
  charge : ∀ f, Cap.exposure d.volume u.ψ.val f = γ * avg f
  score_read : ∀ f q, realPair (score f) (u.F q u.ψ.val) =
    (-3/8*κ*γ) * covariance (precision f) q
  aux_read : ∀ n p q, realPair (aux n p) (u.F q u.ψ.val) = 0
  lift_read : ∀ n p q, realPair (lift n p) (u.F q u.ψ.val) = 0
  reverse_read : ∀ n p q, realPair (u.base n p) (u.F q u.ψ.val) = 0
  score_gram : ∀ f g, realPair (score f) (score g) = B * covariance (precision f) (precision g)
  aux_gram : ∀ l m p q, realPair (aux l p) (aux m q) = B * avg (jets.correction l m p q)
  lift_gram : ∀ l m p q, realPair (lift l p) (lift m q) =
    ∫ z, term d β l m p q z * ρ u.ψ.val z ∂μ
  lift_int : ∀ l m p q, Integrable (fun z => term d β l m p q z * ρ u.ψ.val z) μ
  current_int : ∀ l m p q, Integrable (fun z =>
    Dual.wedge (d.A z) (d.D l m z) p q * ρ u.ψ.val z) μ

variable (c : Channels u d κ β γ B)
include c

theorem Channels.first (n p q : R) :
    realPair (u.hit n p) (u.F q u.ψ.val) = (-3/8*κ*γ) * avg (n*p*q) := by
  have add (x y z : Torus.State μ F) : realPair (x+y) z = realPair x z + realPair y z :=
    by simp only [realPair,inner_add_left,Complex.add_re]
  rw [c.hit,add,add,c.score_read,inverse,c.aux_read,c.lift_read,add_zero,add_zero]

theorem Channels.symmetric (n : R) : Rows u n := by
  intro p q
  rw [c.first,c.first,mul_right_comm n p q]

theorem Channels.contact (h : One.Readout u d.A) (n : R) : Contact u d.volume n κ := by
  intro p
  have sub (x y z : Torus.State μ F) : realPair (x-y) z = realPair x z - realPair y z :=
    by simp only [realPair,inner_sub_left,Complex.sub_re]
  rw [mixed h,Study.velocity,sub,c.first,c.reverse_read,c.charge]
  ring

theorem Channels.gram (l m p q : R) :
    realPair (u.hit l p) (u.hit m q) =
      B * (covariance (precision (l*p)) (precision (m*q)) + avg (jets.correction l m p q)) +
      ∫ z, term d β l m p q z * ρ u.ψ.val z ∂μ := by
  have add (x y z : Torus.State μ F) : realPair (x+y) z = realPair x z + realPair y z :=
    by simp only [realPair,inner_add_left,Complex.add_re]
  have add' (x y z : Torus.State μ F) : realPair x (y+z) = realPair x y + realPair x z :=
    by simp only [realPair,inner_add_right,Complex.add_re]
  simp only [c.hit,add,add',c.score_gram,c.aux_gram,c.lift_gram,c.score_aux,c.score_lift,c.aux_lift,
    flip (c.aux l p) (c.score _),flip (c.lift l p) (c.score _),flip (c.lift l p) (c.aux _ _),
    add_zero,zero_add,mul_add]

theorem Channels.spatial (l m : R) : Spatial u l m d.A (d.D l m) β := by
  intro p q
  refine ⟨c.current_int l m p q,?_⟩
  rw [bracket,c.gram,c.gram,scored_cancel,add_sub_add_left_eq_sub,
      ← integral_sub (c.lift_int l m p q) (c.lift_int m l p q),← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have ht := carrier_spatial d z (β/2) l m p q
  dsimp only at ht ⊢
  rw [← sub_mul,term,term,← map_sub,ht,mul_assoc]

theorem Channels.outside [CompleteSpace F] (hx : u.ψ.val ≠ 0) (h : One.Acts u d)
    (hk : κ ≠ 0) (hi : Integrable (fun z => variation d l m z * ρ u.ψ.val z) μ)
    {i : Fin 3} (hn : l * chart.d i m - m * chart.d i l ≠ 0) :
    ¬ FiniteCurrent (remove (Misses u l m)) u l m := by
  have hr : One.Readout u d.A := ⟨fun p x => by
      simpa only [One.evalCap,d.value] using h p x,
    fun z p => by simpa using d.cs z p⟩
  intro hb
  exact hn (Split.metric hx h (c.symmetric _) (c.symmetric _) (c.contact hr _)
    (c.contact hr _) hb hk (c.spatial _ _) hi i)

#print axioms Channels.first
#print axioms Channels.symmetric
#print axioms Channels.contact
#print axioms Channels.gram
#print axioms Channels.spatial
#print axioms Channels.outside
end Example

end ADM.LapseShell.Dual.Split
