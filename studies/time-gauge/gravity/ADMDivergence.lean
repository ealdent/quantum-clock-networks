import ADMConnection

/-! # Volume factors and covariant divergence

The ADM momentum is a contravariant tensor density of weight one.
Dividing by the volume converts it into an ordinary tensor. These
identities account explicitly for the connection trace in that change.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R]

def dot (X Y : Vec R) := ∑ i, X i * Y i

theorem dot_comm (X Y : Vec R) : dot X Y = dot Y X := by simp only [dot, mul_comm]

theorem dot_add (A B D : Vec R) : dot A (B + D) = dot A B + dot A D := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

theorem dot_sub (A B D : Vec R) : dot A (B - D) = dot A B - dot A D := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem dot_mul (A B : Vec R) (f : R) : dot A (f • B) = f * dot A B := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm f]

theorem dot_sym {A : Tensor R} (h : Sym A) (x y : Vec R) :
    dot x (applyVec A y) = dot y (applyVec A x) := by
  simp only [dot, applyVec, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h i j]; ring

theorem apply_add (A : Tensor R) (x y : Vec R) :
    applyVec A (x + y) = applyVec A x + applyVec A y := by
  ext i
  simp only [applyVec, Pi.add_apply, mul_add, sum_add_distrib]

theorem apply_sub (A : Tensor R) (x y : Vec R) :
    applyVec A (x - y) = applyVec A x - applyVec A y := by
  ext i
  simp only [applyVec, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem apply_mul (A : Tensor R) (x : Vec R) (f : R) :
    applyVec A (f • x) = f • applyVec A x := by
  ext i
  simp only [applyVec, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm f]

theorem scale_apply (A : Tensor R) (x : Vec R) (f : R) :
    applyVec (f • A) x = f • applyVec A x := by
  ext i
  simp only [applyVec, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem scale_act (A B : Tensor R) (f : R) : act (f • A) B = f • act A B := by
  ext i j
  simp only [act, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem act_scale (A B : Tensor R) (f : R) : act A (f • B) = f • act A B := by
  ext i j
  simp only [act, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm f]

theorem top_scale (G : Connection R) (A : Tensor R) (f : R) :
    top G (f • A) = f • top G A := by
  ext i
  simp only [top, Pi.smul_apply, smul_eq_mul]
  rw [pair_comm, pair_mul, pair_comm]

/-- The two contractions of connection terms. -/
theorem trace_act (G : Connection R) (A : Tensor R)
    (hg : ∀ i j k, G i j k = G i k j) (i : I) :
    ∑ k, act (slice G k) A k i = ∑ k, trace G k * A k i := by
  simp only [act, trace, slice, diag, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun a _ => by rw [hg a]

theorem act_top (G : Connection R) (A : Tensor R) (i : I) :
    ∑ k, act A (transpose (slice G k)) k i = top G A i := rfl

variable [Algebra ℝ R] {C : Chart R}

def divT (C : Chart R) (A : Tensor R) : Vec R := fun i => ∑ k, C.d k (A k i)

theorem grad_mul (f h : R) : grad C (f * h) = f • grad C h + h • grad C f := by
  ext i
  simp only [grad, Derivation.leibniz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem dT_scale (f : R) (A : Tensor R) (k : I) :
    dT C k (f • A) = f • dT C k A + C.d k f • A := by
  ext i j
  simp only [dT, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Pi.add_apply]
  rw [mul_comm (A i j)]

theorem div_scale (A : Tensor R) (ha : Sym A) (f : R) :
    divT C (f • A) = f • divT C A + applyVec A (grad C f) := by
  ext i
  simp only [divT, applyVec, grad, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
    Pi.add_apply, mul_sum, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun k _ => by rw [ha k i]

/-- A vector of covector derivatives with first index differentiated. -/
def jac (C : Chart R) (X : Vec R) : Tensor R := fun i j => C.d i (X j)

theorem div_apply (A : Tensor R) (x : Vec R) :
    C.div (applyVec A x) = dot (divT C A) x + pair A (jac C x) := by
  simp only [Electric.Chart.div, applyVec, map_sum, Derivation.leibniz, smul_eq_mul, dot, divT,
    pair, jac, sum_mul, sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

namespace Metric
variable (g : Metric C)

def dens : Tensor R := g.v • g.b

def divCov (T : Tensor R) : Vec R := fun i => ∑ k, g.cov T k k i
def divP (P : Tensor R) : Vec R := divT C P + top g.G P

theorem divergence (T : Tensor R) (i : I) :
    g.divCov T i = g.divP T i + ∑ k, trace g.G k * T k i := by
  simp only [divCov, cov, dT, Pi.add_apply, sum_add_distrib, trace_act g.G T g.torsion, act_top]
  unfold divP divT
  rw [Pi.add_apply]
  abel

theorem cov_scale (f : R) (T : Tensor R) (k : I) :
    g.cov (f • T) k = f • g.cov T k + C.d k f • T := by
  simp only [cov, dT_scale, act_scale, scale_act, smul_add]
  abel

theorem div_cov_scale {T : Tensor R} (h : Sym T) (f : R) :
    g.divCov (f • T) = f • g.divCov T + applyVec T (grad C f) := by
  ext i
  simp only [divCov, cov_scale, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
    mul_sum, applyVec, grad]
  congr 1
  exact sum_congr rfl fun k _ => by rw [h k i, mul_comm]

theorem div_weight (T : Tensor R) : g.divP (g.v • T) = g.v • g.divCov T := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, divergence]
  simp only [divP, top_scale, divT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
    g.parallel, sum_add_distrib, mul_add, mul_sum, sum_mul, trace, slice, diag]
  simp only [mul_left_comm, mul_comm]
  abel

theorem div_dens : divT C g.dens + top g.G g.dens = 0 := by
  change g.divP (g.v • g.b) = 0
  rw [div_weight]
  ext i
  simp [divCov, cov_inverse]

theorem d_dens (k : I) :
    dT C k g.dens =
      trace g.G k • g.dens -
        (act (slice g.G k) g.dens + act g.dens (transpose (slice g.G k))) := by
  have e := g.cov_scale g.v g.b k
  rw [g.cov_inverse, smul_zero, zero_add, g.parallel, mul_comm g.v, mul_smul] at e
  exact eq_sub_of_add_eq e

/-- Current from the divergence of the varied Ricci tensor. -/
def current (X : Connection R) : Vec R := top X g.dens - applyVec g.dens (trace X)

/-- Express the same current entirely through the variation of the metric. -/
theorem current_change {T : Tensor R} (ht : Sym T) :
    g.current (g.change T) =
      g.v • (g.divCov T - applyVec g.b (grad C (pair g.q T))) := by
  have e (i : I) : g.divCov T i = applyVec g.b (trace (g.change T)) i + top (g.change T) g.b i := by
    simp only [divCov, ← g.change_metric ht, Pi.add_apply, sum_add_distrib, act_top,
      trace_act _ _ (g.change_sym ht)]
    congr 1
    exact sum_congr rfl fun k _ => by rw [g.sb k i, mul_comm]
  have ht' : grad C (pair g.q T) = trace (g.change T) + trace (g.change T) :=
    funext fun k => (g.change_trace ht k).symm.trans (two_mul _)
  rw [current, dens, top_scale, scale_apply, ← smul_sub, ht', apply_add]
  congr 1
  ext i
  rw [Pi.sub_apply, Pi.sub_apply, Pi.add_apply, e]
  abel

end Metric
#print axioms Metric.div_weight
#print axioms Metric.div_dens
#print axioms Metric.current_change
end ADM
