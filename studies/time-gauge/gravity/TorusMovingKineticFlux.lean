import TorusMovingKineticJets

/-! # Weighted momentum flux and the scalar corrector

The product rule and connection error is estimated against the reduced
part. The remaining two terms have the three-index cancellations.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball)
open TorusAtlas.Local (JointAt)
open TorusStaticKin (hess reduce)
open TorusLapse (Cap)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {s c ε η δ C K : ℝ} {u : Atlas s c}

namespace Kinetic

variable {z : Q} {a : R}

theorem weighted_div (a : R) (A : Tensor R) :
    divT chart (a • A) = a • divT chart A + fun j => ∑ k, chart.d k a * A k j := by
  funext j
  simp only [divT,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Derivation.leibniz,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem grad_cost (hd : ∀ x k, |eval x (chart.d k a)| ≤ η) (A : Tensor R) :
    W (fun j => ∑ k, chart.d k a * A k j) ≤ 9*η*M A := by
  have hη := (abs_nonneg _).trans (hd 0 0)
  rw [show 9*η*M A = 3*(3*(η*M A)) by ring]
  refine gauge_W_entries fun j => gauge_L_sum fun k => ?_
  exact (L_mul (fun x => hd x k) _).trans (mul_le_mul_of_nonneg_left (L_tensor A k j) hη)

theorem div_cost (ha : ∀ x, |eval x a| ≤ η) (hd : ∀ x k, |eval x (chart.d k a)| ≤ η)
    (A : Tensor R) : W (divT chart (a • A)) ≤ η * W (divT chart A) + 9*η*M A := by
  rw [weighted_div]
  exact (W_add _ _).trans (add_le_add (W_mul ha _) (grad_cost hd A))

def defect (z : Q) (a : R) (A : Tensor R) :=
  divT chart (a • A) - a • (g z).divP A

theorem Jets.defect_bound (h : Jets z a η) (hη : η ≤ 2) (A : Tensor R) :
    W (defect z a A) ≤ 1953*η*M A := by
  have ht : W (top (g z).G A) ≤ 3*(9*(36*η)*M A) := by
    refine gauge_W_entries fun j => ?_
    rw [top,pair_comm]
    exact gauge_pair_cap (A := (g z).G j)
      (fun x i k => (h.connection hη j i k).1 x) A
  have hm := (W_mul h.abs _).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hg := grad_cost h.da A
  rw [defect,weighted_div,Metric.divP,smul_add,add_sub_add_left_eq_sub]
  rw [sub_eq_add_neg]
  apply (W_add _ _).trans
  rw [← neg_one_smul ℝ _,W_smul,abs_neg,abs_one,one_mul]
  linarith only [hg,hm]

/-- Exact decomposition before any estimate of the Hessian of the corrector. -/
theorem decompose (z : Q) (a : R) (B : Tensor R) (f : R) :
    let U := reduce (g z).b B f
    let D := gaugePart z f
    let h := grad chart f
    avg (a * kin (g z).q B B) =
      avg (a * kin (g z).q U U) +
      avg (dot (a • (g z).divP B) h) + avg (dot (defect z a U) h) +
      (1/2:ℝ)*avg (dot (divT chart (a • D)) h) -
      avg (a * dot ((g z).divP D) h) := by
  intro U D h
  have he : divT chart (a • B) =
      a • (g z).divP B + defect z a U + divT chart (a • D) - a • (g z).divP D := by
    have ht : top (g z).G (U + D) = top (g z).G U + top (g z).G D := by
      funext j
      exact add_pair U D _
    have hd : (g z).divP (U+D) = (g z).divP U + (g z).divP D := by
      simp only [Metric.divP,LatticeLift.div_add,ht]
      abel
    rw [← show U+D=B from gauge_split z B f,smul_add,LatticeLift.div_add,
      hd,smul_add,defect]
    abel
  rw [weighted_kin,he]
  change avg (a * kin (g z).q U U) + avg (dot _ h) - (1/2:ℝ)*avg (dot (divT chart (a • D)) h) = _
  simp only [dot_comm _ h,dot_sub,dot_add,map_add,map_sub,dot_mul]
  exact (show ∀ k p q t r : ℝ, k + (p + q + t - r) - 1/2*t = k + p + q + 1/2*t - r by
    intros; ring) _ _ _ _ _

#print axioms div_cost
#print axioms Jets.defect_bound
#print axioms decompose
end Kinetic
end ADM.Quantum.Motion.Moving
