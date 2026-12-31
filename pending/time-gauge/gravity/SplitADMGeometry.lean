import SplitADMBase
import ADMComplete

/-!
The polynomial curvature numerator. Differentiate the first-kind relation
C = q Γ before multiplying by the cofactor matrix. This leaves one second
derivative or a product of two first derivatives in each summand.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Finset

section General

variable {S : Type} [CommRing S] [Algebra ℝ S] (C : Chart S)

def gamma (a : Tensor S) := levi C a (cof a)

def gammaD (a : Tensor S) (d : I) : Connection S := fun k i j =>
  ∑ l, cof a k l * (det a * C.d d (firstKind C a l i j) -
    ∑ u, C.d d (a l u) * gamma C a u i j)

def ricciNum (a : Tensor S) : Tensor S := fun i j =>
  ∑ k, (gammaD C a k k i j +
    (∑ l, gamma C a l k l) * gamma C a k i j -
    (∑ l, gamma C a k i l * gamma C a l k j) - gammaD C a i k j k)

def potentialNum (a : Tensor S) : S := -(pair (cof a) (ricciNum C a))

def kineticNum (a P : Tensor S) : S :=
  det a ^ 2 * (pair P (both a P) - half S * pair a P ^ 2)

def density (a P : Tensor S) : S := kineticNum a P + potentialNum C a

def beta (a : Tensor S) (f g : S) : Vec S :=
  det a ^ 4 • applyVec (cof a) (Metric.wedge C f g)

def vac (P : Tensor S) (hp : Sym P) : State S := ⟨P,hp,0,0,0,0⟩

variable {C} (g : Metric C)

theorem cof_metric : cof g.q = det g.q • g.b := by
  have h := congrArg (fun M => act M g.b) (adjugate g.q)
  simpa only [sym_transpose (cofactor_sym g.sq), act_assoc, g.reverse,
    act_delta, scale_act, delta_act] using h

theorem gamma_metric (k i j : I) : gamma C g.q k i j = det g.q * g.G k i j := by
  rw [gamma, levi, cof_metric]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, g.lower_first]
  exact congrArg (det g.q * ·) (sum_hit _ _ g.inverse (fun l => g.G l i j) k)

theorem gammaD_metric (d k i j : I) :
    gammaD C g.q d k i j = det g.q ^ 2 * C.d d (g.G k i j) := by
  have aux (l : I) :
      det g.q * C.d d (firstKind C g.q l i j) -
        (∑ u, C.d d (g.q l u) * gamma C g.q u i j) =
      det g.q * ∑ u, g.q l u * C.d d (g.G u i j) := by
    have e := congrArg (C.d d) (g.lower_first l i j)
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib] at e
    have m : (∑ u, C.d d (g.q l u) * gamma C g.q u i j) =
        det g.q * ∑ u, g.G u i j * C.d d (g.q l u) := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by rw [gamma_metric]; ring
    rw [m, e]
    ring
  unfold gammaD
  simp only [aux]
  rw [cof_metric]
  have x := sum_hit _ _ g.inverse (fun u => C.d d (g.G u i j)) k
  rw [← x]
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem ricciNum_metric :
    ricciNum C g.q = (det g.q ^ 2) • ricci C g.G := by
  funext i j
  have ht (k : I) : (∑ l, gamma C g.q l k l) = det g.q * trace g.G k := by
    simp only [gamma_metric, ← mul_sum, trace, diag, slice]
  have hp (k : I) : (∑ l, gamma C g.q k i l * gamma C g.q l k j) =
      det g.q^2 * act (g.G k) (slice g.G k) i j := by
    rw [act, mul_sum]
    exact sum_congr rfl fun l _ => by rw [gamma_metric, gamma_metric, slice]; ring
  have he : ricci C g.G i j = ∑ k, (C.d k (g.G k i j) +
      trace g.G k * g.G k i j - act (g.G k) (slice g.G k) i j - C.d i (g.G k j k)) := by
    simp only [ricci, Pi.sub_apply, Pi.add_apply, sum_apply, dT, Pi.smul_apply, smul_eq_mul,
      jac, trace, diag, slice, map_sum, sum_sub_distrib]
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, he, mul_sum, ricciNum]
  exact sum_congr rfl fun k _ => by rw [ht, hp, gammaD_metric, gammaD_metric, gamma_metric]; ring

theorem potentialNum_metric : potentialNum C g.q = -(det g.q ^ 3 * g.ric) := by
  rw [potentialNum, ricciNum_metric, pair_mul, cof_metric, pair_comm, pair_mul, pair_comm, Metric.ric]
  ring

theorem vacuum_energy (P : Tensor S) (h : Sym P) :
    g.energy (vac P h) (minimal 0) =
      g.w * (pair P (both g.q P) - half S * pair g.q P ^ 2) - g.v * g.ric := by
  have hz : grad C 0 = 0 := funext fun _ => map_zero _
  have ho : outer (0 : Vec S) 0 = 0 := by ext i j; simp [outer]
  simp only [Metric.energy, Metric.kinetic, Metric.tau, Metric.normGrad, vac, minimal, hz, ho,
    pair_zero, constR, map_zero, half]
  ring

theorem density_metric (hv : g.v*g.v = det g.q) (P : Tensor S) (h : Sym P) :
    density C g.q P = g.v ^ 5 * g.energy (vac P h) (minimal 0) := by
  rw [density, kineticNum, potentialNum_metric, ← hv, vacuum_energy]
  linear_combination -(g.v ^ 4 * (pair P (both g.q P) - half S * pair g.q P ^ 2)) * g.volume

end General

#print axioms cof_metric
#print axioms gamma_metric
#print axioms gammaD_metric
#print axioms ricciNum_metric
#print axioms potentialNum_metric
#print axioms vacuum_energy
#print axioms density_metric

end ADM.SplitADM
