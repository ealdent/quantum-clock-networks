import ADMLevi
import ADMBridge

/-! # First variations through the ADM curvature and potential

A prolongation takes a local expression to its value and directional
derivative. Its product uses the square-zero multiplication on jets.
We first prove the coefficient rules on arbitrary spatial algebras.
The use of ordinary directional limits on the torus comes later.
-/
noncomputable section
namespace ADM
open Finset
variable {S R : Type} [CommRing S] [Algebra ℝ S] [CommRing R] [Algebra ℝ R]
variable {C : Chart S} {D : Chart R}

structure Prolong (C : Chart S) (D : Chart R) where
  j : S →+ Jet R
  mul : ∀ x y, j (x*y) = j x ⋆ j y
  constant : ∀ r : ℝ, j (constR S r) = (constR R r,0)
  diff : ∀ i x, j (C.d i x) = jetD D i (j x)

namespace Prolong
variable (P : Prolong C D)

theorem one : P.j 1 = (1,0) := by
  simpa only [constR, map_one] using P.constant 1

theorem two : P.j 2 = (2,0) := by
  simpa only [constR, map_ofNat] using P.constant 2

theorem half_const : P.j (half S) = (half R,0) := P.constant _

def tensor (A : Tensor S) : Tensor (Jet R) := fun i k => P.j (A i k)
def connection (G : Connection S) : Connection (Jet R) := fun k => P.tensor (G k)

theorem pair_j (A B : Tensor S) :
    P.j (pair A B) = jetPair (P.tensor A) (P.tensor B) := by
  simp only [pair, jetPair, map_sum, P.mul, tensor]

theorem act_j (A B : Tensor S) :
    P.tensor (act A B) = actJ (P.tensor A) (P.tensor B) := by
  funext i k
  simp only [act, tensor, actJ, map_sum, P.mul]

theorem delta_j : P.tensor delta = jetT delta 0 := by
  funext i k
  by_cases h : i = k <;> simp [tensor, delta, jetT, h, P.one]
  rfl

theorem tensor_eq (A : Tensor S) (B : Tensor R)
    (h : ∀ i k, (P.j (A i k)).1 = B i k) :
    P.tensor A = jetT B (fun i k => (P.j (A i k)).2) := by
  funext i k
  simp only [tensor, jetT, ← h]

theorem ricci_j (G : Connection S) :
    P.tensor (ricci C G) = jetRicci D (P.connection G) := by
  funext i k
  simp only [tensor, ricci, jetRicci, Pi.sub_apply, sum_apply, Pi.add_apply,
    dT, Pi.smul_apply, smul_eq_mul, trace, diag, act, slice, jac, map_sum, map_add,
    map_sub, P.mul, P.diff, jetTrace, connection]
  congr 1
  apply Prod.ext <;> simp only [jetD, Prod.fst_sum, Prod.snd_sum, map_sum]

variable (s : Metric C) (g : Metric D) {T : Tensor R}

theorem inverse_j
    (hq : P.tensor s.q = jetT g.q (both g.q T))
    (hb : ∀ i k, (P.j (s.b i k)).1 = g.b i k) :
    P.tensor s.b = jetT g.b (-T) := by
  let B : Tensor R := fun i k => (P.j (s.b i k)).2
  have e : P.tensor s.b = jetT g.b B := P.tensor_eq _ _ hb
  have h := congrArg P.tensor s.inverse
  rw [P.act_j, e, hq, actJ_eq, P.delta_j] at h
  have h' : act B g.q + act g.b (both g.q T) = 0 :=
    funext fun i => funext fun k => congrArg Prod.snd (congrFun (congrFun h i) k)
  have he := add_right_cancel (h'.trans (g.inverse_change T).symm)
  have hb' : B = -T := by
    simpa only [act_assoc, g.reverse, act_delta] using congrArg (fun A => act A g.b) he
  rw [e, hb']

theorem first_j (hq : P.tensor s.q = jetT g.q (both g.q T)) (k i l : I) :
    P.j (firstKind C s.q k i l) =
      (firstKind D g.q k i l, firstKind D (both g.q T) k i l) := by
  have e (a b : I) : P.j (s.q a b) = (g.q a b, both g.q T a b) :=
    congrFun (congrFun hq a) b
  apply Prod.ext <;>
    simp only [firstKind, P.mul, P.half_const, map_add, map_sub, P.diff, e,
      jetD, jetMul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      zero_mul, zero_add]

theorem connection_j (ht : Sym T)
    (hq : P.tensor s.q = jetT g.q (both g.q T))
    (hb : P.tensor s.b = jetT g.b (-T)) :
    P.connection s.G = jetG g.G (g.change T) := by
  have e (a b : I) : P.j (s.b a b) = (g.b a b, -T a b) :=
    congrFun (congrFun hb a) b
  funext a i l
  have hs : s.G a i l = ∑ k, s.b a k * firstKind C s.q k i l := by
    simp_rw [s.lower_first]
    exact (sum_hit s.b s.q s.inverse (fun j => s.G j i l) a).symm
  change P.j (s.G a i l) = _
  rw [hs]
  simp only [map_sum, P.mul, e, P.first_j s g hq]
  exact g.connection_derivative ht a i l

theorem outer_j {f : S} {b a : R} (hf : P.j f = (b,a)) :
    P.tensor (outer (grad C f) (grad C f)) =
      outerJ (fun i => jetD D i (b,a)) (fun i => jetD D i (b,a)) := by
  funext i k
  simp only [tensor, outer, grad, P.mul, P.diff, hf, outerJ]

theorem kinetic_j (p : Coupling) (u : State S) (z : State R)
    (hq : P.tensor s.q = jetT g.q (both g.q T)) :
    P.j (s.kinetic u.rest p) =
      let q := jetT g.q (both g.q T)
      let π := jetT z.rest.P 0
      let τ := jetPair q π
      jetPair π (actJ q (actJ π (transpose q))) - (constR R p.lam, 0) ⋆ τ ⋆ τ := by
  have h0 : P.tensor u.rest.P = jetT z.rest.P 0 := by
    funext i k
    simp [tensor, State.rest, jetT]
    rfl
  have ht : P.tensor (transpose s.q) = transpose (P.tensor s.q) := rfl
  simp only [Metric.kinetic, Metric.tau, both_act, pow_two, ← mul_assoc,
    map_sub, P.mul, P.pair_j, P.act_j, ht, hq, h0, P.constant]

/-- Actual differentiation of every factor in the rest energy,
including the two spatial derivatives of the metric. -/
theorem energy_j (p : Coupling) (u : State S) (z : State R) (a : R) (ht : Sym T)
    (hq : P.tensor s.q = jetT g.q (both g.q T))
    (hb : ∀ i k, (P.j (s.b i k)).1 = g.b i k)
    (hv : P.j s.v = (g.v, g.dv T))
    (hw : P.j s.w = (g.w, g.dw T))
    (hf : P.j u.φ = (z.φ,a))
    (hV : P.j u.V = (z.V,z.Vφ*a)) :
    P.j (s.energy u.rest p) = g.energyJet z.rest p T 0 a 0 := by
  have hb' := P.inverse_j s g hq hb
  have hG := P.connection_j s g ht hq hb'
  have hφ : P.j u.rest.φ = (z.rest.φ,a) := hf
  have hu : P.j u.rest.V = (z.rest.V,z.rest.Vφ*a) := hV
  have hρ : P.j u.rest.ρ = (z.rest.ρ,0) := map_zero P.j
  have hΛ : P.j (2 * constR S p.Λ) = (2 * constR R p.Λ,0) := by
    simp only [P.mul, P.two, P.constant, jetMul, zero_mul, mul_zero, add_zero]
  simp only [Metric.energy, Metric.ric, Metric.normGrad, Metric.energyJet, pow_two, ← mul_assoc,
    map_add, map_sub, hΛ, P.mul, hv, hw, hρ, hu, P.half_const, P.constant,
    P.kinetic_j s g p u z hq, P.pair_j, hb', P.ricci_j, hG, P.outer_j hφ]

#print axioms inverse_j
#print axioms connection_j
#print axioms ricci_j
#print axioms energy_j

end Prolong
end ADM
