import TorusMovingCancelTest

/-! # The covariant divergence contracted against the correcting gradient

These estimates use the Levi-Civita connection of the same ADM data as
the correction. They hold either for an exterior C¹ multiplier or for a
C² multiplier inside the covariant divergence. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusStaticKin (lap hess correction)
open TorusLapse (Cap)
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z z' : Q} {J J' : Tensor R} {a a' b : R} {ε δ m : ℝ}
open Corrector (Bound)

/-- The C¹ size of the connection follows from metric jets.
The bound on the first derivative of the inverse need not be small here. -/
theorem levi_D_jet (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) 2)
    (hq : ∀ x k, Cap x (dT chart k (g z).q) ε)
    (hq' : ∀ x r k, Cap x (dT chart r (dT chart k (g z).q)) ε)
    (j i k : I) : Bound True ((g z).G j i k) (36*ε) := by
  have gb (u v : I) : Bound True ((g z).b u v) 2 :=
    ⟨fun x => hb x u v,fun _ x r => hd x r u v⟩
  have gq (p u v : I) : Bound True (chart.d p ((g z).q u v)) ε :=
    ⟨fun x => hq x p u v,fun _ x r => hq' x r p u v⟩
  have ghalf : Bound True (half R) (1/2) := by
    constructor
    · intro x
      change |(1/2:ℝ)| ≤ 1/2
      norm_num
    intro _ x r
    rw [d_half,map_zero,abs_zero]
    norm_num
  change Bound True (∑ l, (g z).b j l * firstKind chart (g z).q l i k) (36*ε)
  rw [show 36*ε = 3*(2*2*(2*(1/2)*(ε+ε+ε))) by ring]
  exact Bound.sum fun l => (gb j l).mul (ghalf.mul
    (((gq i l k).add (gq k l i)).sub (gq l i k)))

theorem top_metric_D_test (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) 2)
    (hq : ∀ x k, Cap x (dT chart k (g z).q) ε)
    (hq' : ∀ x r k, Cap x (dT chart r (dT chart k (g z).q)) ε)
    (ha : ∀ x, |eval x a| ≤ 2) (da : ∀ x k, |eval x (chart.d k a)| ≤ 2)
    (f : R) : |avg (a * dot (top (g z).G (gaugePart z f)) (grad chart f))| ≤
      36*32768*ε*W (grad chart f)^2 := by
  have hε := (abs_nonneg _).trans (hq 0 0 0 0)
  have ga : Bound True a 2 := ⟨ha,fun _ => da⟩
  have gb (i j : I) : Bound True ((g z).b i j) 2 :=
    ⟨fun x => hb x i j,fun _ x r => hd x r i j⟩
  rw [dot_comm,← dot_mul,dot_comm,top_weight_D_eq]
  apply (hitHess_test (m:=3*(2*(36*ε)*64)) _ _).trans
  · linarith only [mul_nonneg hε (sq_nonneg (W (grad chart f)))]
  intro x r i j k l
  exact (Bound.sum (fun u => (levi_D_jet hb hd hq hq' j i u).mul
    (Corrector.symbol ga gb i u k l))).2 trivial x r

/-- C¹ weight outside the divergence. -/
theorem divP_D_weight_test (he : ε ≤ 1) (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε)
    (hd' : ∀ x r k, Cap x (dT chart r (dT chart k (g z).b)) ε)
    (hq : ∀ x k, Cap x (dT chart k (g z).q) ε)
    (hq' : ∀ x r k, Cap x (dT chart r (dT chart k (g z).q)) ε)
    (ha : ∀ x, |eval x a| ≤ 2) (da : ∀ x k, |eval x (chart.d k a)| ≤ 2)
    (f : R) : |avg (a * dot ((g z).divP (gaugePart z f)) (grad chart f))| ≤
      37*32768*ε*W (grad chart f)^2 := by
  have hh := div_D_weight_test he hb hd hd' ha da f
  have ht := top_metric_D_test hb
    (fun x k i j => (hd x k i j).trans (he.trans (by norm_num))) hq hq' ha da f
  rw [Metric.divP,dot_comm,dot_add,dot_comm (grad chart f),dot_comm (grad chart f),
    mul_add,map_add]
  exact (abs_add_le _ _).trans ((add_le_add hh ht).trans_eq (by ring))

/-- C² weight inside the divergence of an ADM tensor density. -/
theorem divP_weight_D_test (he : ε ≤ 1) (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε)
    (hd' : ∀ x r k, Cap x (dT chart r (dT chart k (g z).b)) ε)
    (hq : ∀ x k, Cap x (dT chart k (g z).q) ε)
    (hq' : ∀ x r k, Cap x (dT chart r (dT chart k (g z).q)) ε)
    (ha : ∀ x, |eval x a| ≤ 2) (da : ∀ x k, |eval x (chart.d k a)| ≤ ε)
    (da' : ∀ x r k, |eval x (chart.d r (chart.d k a))| ≤ ε)
    (f : R) : |avg (dot ((g z).divP (a • gaugePart z f)) (grad chart f))| ≤
      37*32768*ε*W (grad chart f)^2 := by
  have hh := div_weight_D_test he hb hd hd' ha da da' f
  have ht := top_metric_D_test hb
    (fun x k i j => (hd x k i j).trans (he.trans (by norm_num))) hq hq' ha
    (fun x k => (da x k).trans (he.trans (by norm_num))) f
  rw [Metric.divP,top_scale,dot_comm,dot_add,dot_mul,dot_comm (grad chart f),
    dot_comm (grad chart f),map_add]
  exact (abs_add_le _ _).trans ((add_le_add hh ht).trans_eq (by ring))

#print axioms levi_D_jet
#print axioms top_metric_D_test
#print axioms divP_D_weight_test
#print axioms divP_weight_D_test

end ADM.Quantum.Motion.Moving
