import ADMDivergence

/-!
# Variation of the Ricci tensor and its exact divergence

A jet (a,da) represents a + ε da modulo ε². Addition, subtraction,
and finite sums are componentwise. The product ⋆ is the dual-number
product. Spatial derivatives act componentwise. In particular the
Ricci variation is obtained from the coordinate formula itself.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R]

abbrev Jet (R : Type) := R × R
def jetMul (x y : Jet R) : Jet R := (x.1 * y.1, x.2 * y.1 + x.1 * y.2)
scoped infixl:70 " ⋆ " => ADM.jetMul

def jetPair (A B : Tensor (Jet R)) : Jet R := ∑ i, ∑ j, A i j ⋆ B i j
def jetT (A D : Tensor R) : Tensor (Jet R) := fun i j => (A i j, D i j)
def jetG (A D : Connection R) : Connection (Jet R) := fun i j k => (A i j k, D i j k)

theorem jetPair_eq (A B D E : Tensor R) :
    jetPair (jetT A D) (jetT B E) = (pair A B, pair D B + pair A E) := by
  ext <;> simp only [jetPair, jetT, jetMul, Prod.fst_sum, Prod.snd_sum, pair, sum_add_distrib]

theorem pair_sum (A : Tensor R) (B : I → Tensor R) :
    pair A (∑ k, B k) = ∑ k, pair A (B k) := by
  simp only [pair, Finset.sum_apply, mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]

variable [Algebra ℝ R] {C : Chart R}

def jetD (C : Chart R) (k : I) (x : Jet R) : Jet R := (C.d k x.1, C.d k x.2)

theorem jetD_product (C : Chart R) (k : I) (x y : Jet R) :
    jetD C k (x ⋆ y) = jetD C k x ⋆ y + x ⋆ jetD C k y := by
  ext <;> simp only [jetD, jetMul, map_add, Derivation.leibniz, smul_eq_mul,
    Prod.fst_add, Prod.snd_add] <;> ring

/-- Ricci with the derivative of the trace in the first index. The
transpose convention gives the same scalar contraction. -/
def ricci (C : Chart R) (G : Connection R) : Tensor R :=
  (∑ k, (dT C k (G k) + trace G k • G k - act (G k) (slice G k))) - jac C (trace G)

def jetTrace (Y : Connection (Jet R)) (k : I) := ∑ i, Y i k i

def jetRicci (C : Chart R) (Y : Connection (Jet R)) : Tensor (Jet R) :=
  fun i j =>
    (∑ k, (jetD C k (Y k i j) + jetTrace Y k ⋆ Y k i j -
      ∑ l, Y k i l ⋆ Y l k j)) - jetD C i (jetTrace Y j)

def component (C : Chart R) (G X : Connection R) (k : I) : Tensor R :=
  dT C k (X k) + trace G k • X k + trace X k • G k -
    act (X k) (slice G k) - act (transpose (slice G k)) (X k)

def ricciChange (C : Chart R) (G X : Connection R) : Tensor R :=
  (∑ k, component C G X k) - jac C (trace X)

/-- Differentiate the coordinate formula. The quadratic connection
term contributes two distinct contractions. -/
theorem ricci_variation (G X : Connection R) (ht : ∀ i k l, G i k l = G i l k) :
    jetRicci C (jetG G X) = jetT (ricci C G) (ricciChange C G X) := by
  ext i j
  · simp only [jetRicci, jetG, jetT, jetD, jetTrace, jetMul, Prod.fst_sub, Prod.fst_add,
      Prod.fst_sum, ricci, jac, trace, slice, diag, dT, act, Pi.add_apply, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · have cross :
        (∑ k, ∑ l, G k i l * X l k j) = ∑ k, ∑ l, G l k i * X k l j := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun l _ => by rw [ht l i]
    simp only [jetRicci, jetG, jetT, jetD, jetTrace, jetMul, Prod.snd_sub, Prod.snd_add,
      Prod.snd_sum, Prod.fst_sum, ricciChange, component, jac, trace, slice, diag, dT, act,
      Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose,
      sum_add_distrib, sum_sub_distrib]
    rw [cross]
    abel

namespace Metric
variable (g : Metric C)

theorem palatini_component (X : Connection R) (k : I) :
    pair g.dens (component C g.G X k) =
      C.d k (top X g.dens k) + trace X k * top g.G g.dens k := by
  unfold top component
  rw [dT_pair, d_dens, pair_sub, pair_sub, pair_add, pair_add, pair_mul, pair_mul,
    pair_comm (_ - _), pair_sub, pair_mul, pair_add, pair_comm (X k) g.dens,
    pair_comm (X k) (act _ _), pair_comm (X k) (act _ _),
    pair_act_right g.dens (X k), pair_act g.dens (transpose _), transpose_transpose]
  abel

/-- No integration or boundary condition has been used at this point. -/
theorem palatini (X : Connection R) :
    pair g.dens (ricciChange C g.G X) = C.div (g.current X) := by
  rw [ricciChange, pair_sub, pair_sum]
  simp_rw [g.palatini_component]
  rw [sum_add_distrib]
  have dd : divT C g.dens = -top g.G g.dens := eq_neg_of_add_eq_zero_left g.div_dens
  have sub (x y : Vec R) : C.div (x-y) = C.div x - C.div y := by
    simp only [Electric.Chart.div, Pi.sub_apply, map_sub, sum_sub_distrib]
  rw [current, sub, div_apply, dd, dot_comm]
  simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib, Electric.Chart.div]
  abel

/-- One integration by parts moves the derivative onto the lapse.
The only global assumption is the given Stokes integral. -/
theorem palatini_smeared (L : Integral C) (N : R) (X : Connection R) :
    L.avg (N * pair g.dens (ricciChange C g.G X)) =
      - L.avg (dot (grad C N) (g.current X)) := by
  rw [palatini]
  simp only [dot, grad, Electric.Chart.div, mul_sum, map_sum, L.parts, sum_neg_distrib, neg_neg]

end Metric
#print axioms jetD_product
#print axioms ricci_variation
#print axioms Metric.palatini
#print axioms Metric.palatini_smeared
end ADM
