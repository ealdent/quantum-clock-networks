import ADMKineticMap

/-!
# Second lapse difference of the actual potential variation

After the first integration by parts in dPotential, each lapse occurs
with at most one derivative. Moving the two external weights onto the
test variation isolates one derivative on each weight. The matter and
cosmological terms disappear before the final integration.
-/
noncomputable section
namespace ADM.Quantum.Forced
set_option maxHeartbeats 1600000

variable {A : Type} [CommRing A]

private theorem scale_dot (a : A) (x y : Vec A) :
    dot (a • x) y = a * dot x y := by
  rw [dot_comm,dot_mul,dot_comm]

private theorem add_dot (x y w : Vec A) :
    dot (x+y) w = dot x w + dot y w := by
  rw [dot_comm,dot_add,dot_comm w x,dot_comm w y]

variable [Algebra ℝ A] {C : Chart A} (m : Metric C) (z : State A) (Λ : ℝ)

private theorem local_scale (a u : A) (T : Tensor A) :
    m.potentialLocal z Λ (a • T) (a * u) = a * m.potentialLocal z Λ T u := by
  rw [← m.potential_local,← m.potential_local,m.local_scale]

private theorem trace_up (H : Tensor A) :
    pair m.q (both m.b H) = pair m.b H := by
  rw [pair_both _ _ _ m.sb,both_act,sym_transpose m.sb,← act_assoc,
    m.inverse,delta_act,pair_comm]

/-- This equality is local once dPotential has been integrated by parts.
The axes of the two gradients need not agree. -/
theorem variation_difference (L : Integral C) (a b f : A) (p : Symbol.Field A)
    (hp : Sym p.1) :
    let X := outer (grad C a) (grad C b) + outer (grad C b) (grad C a)
    m.dPotential z Λ L (a*b*f) p.1 p.2 -
      m.dPotential z Λ L (b*f) (a • p).1 (a • p).2 -
      m.dPotential z Λ L (a*f) (b • p).1 (b • p).2 +
      m.dPotential z Λ L f ((a*b) • p).1 ((a*b) • p).2 =
    Symbol.test L ((f*m.v) • ((pair m.b X) • m.b - both m.b X),0) p := by
  dsimp only [Metric.dPotential,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Symbol.test]
  rw [← map_sub,← map_sub,← map_add]
  apply congrArg L.avg
  rw [Symbol.contract,zero_mul,add_zero,scale_pair,sub_pair,scale_pair,
    pair_comm (both m.b _),pair_both _ p.1 _ m.sb,pair_comm (_+_) (both m.b p.1)]
  simp only [both_mul,local_scale,m.div_cov_scale (both_sym m.b hp),pair_mul,
    trace_up,grad_mul,apply_add,apply_mul,add_dot,scale_dot,dot_add,dot_sub,dot_mul,
    pair_add,pair_outer]
  ring

#print axioms variation_difference
end ADM.Quantum.Forced
