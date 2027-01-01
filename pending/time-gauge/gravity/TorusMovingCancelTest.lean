import TorusMovingCancelNorm

/-! # Weighted trilinear gauge contractions at variable inverse metric

For the derivative of a weighted tensor the weight needs two derivatives.
For a weight outside the divergence only one derivative enters. -/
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

private theorem inverse_jet (he : ε ≤ 1) (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε) (i j : I) :
    Bound True ((g z).b i j) 2 :=
  ⟨fun x => hb x i j, fun _ x k => (hd x k i j).trans (he.trans (by norm_num))⟩

private theorem symbol_gradient (he : ε ≤ 1) (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε)
    (hd' : ∀ x r k, Cap x (dT chart r (dT chart k (g z).b)) ε)
    (ha : ∀ x, |eval x a| ≤ 2) (da : ∀ x k, |eval x (chart.d k a)| ≤ ε)
    (da' : ∀ x r k, |eval x (chart.d r (chart.d k a))| ≤ ε)
    (i j k l : I) :
    Bound True (chart.d i (correctorSymbol a (g z).b i j k l)) (96*ε) := by
  have ga : Bound True a 2 :=
    ⟨ha,fun _ x k => (da x k).trans (he.trans (by norm_num))⟩
  exact Corrector.symbol_d ga (inverse_jet he hb hd)
    ⟨fun x => da x i,fun _ x r => da' x r i⟩
    (fun m n => ⟨fun x => hd x i m n,fun _ x r => hd' x r i m n⟩) i j k l

theorem div_weight_D_test (he : ε ≤ 1) (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε)
    (hd' : ∀ x r k, Cap x (dT chart r (dT chart k (g z).b)) ε)
    (ha : ∀ x, |eval x a| ≤ 2) (da : ∀ x k, |eval x (chart.d k a)| ≤ ε)
    (da' : ∀ x r k, |eval x (chart.d r (chart.d k a))| ≤ ε)
    (f : R) : |avg (dot (divT chart (a • gaugePart z f)) (grad chart f))| ≤
      32768*ε*W (grad chart f)^2 := by
  have hε := (abs_nonneg _).trans (hd 0 0 0 0)
  rw [div_weight_D_eq]
  apply (hitHess_test (m:=96*ε) _ _).trans
  · linarith only [mul_nonneg hε (sq_nonneg (W (grad chart f)))]
  exact fun x r i j k l => (symbol_gradient he hb hd hd' ha da da' i j k l).2 trivial x r

theorem hitHess_weight (a : R) (C : I → I → I → I → R) (f : R) :
    a • hitHess C f = hitHess (fun i j k l => a * C i j k l) f := by
  funext j
  simp only [hitHess,Pi.smul_apply,smul_eq_mul,mul_smul_comm,mul_sum,mul_assoc]

theorem div_D_weight_test (he : ε ≤ 1) (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε)
    (hd' : ∀ x r k, Cap x (dT chart r (dT chart k (g z).b)) ε)
    (ha : ∀ x, |eval x a| ≤ 2) (da : ∀ x k, |eval x (chart.d k a)| ≤ 2)
    (f : R) : |avg (a * dot (divT chart (gaugePart z f)) (grad chart f))| ≤
      32768*ε*W (grad chart f)^2 := by
  have hε := (abs_nonneg _).trans (hd 0 0 0 0)
  have ga : Bound True a 2 := ⟨ha,fun _ => da⟩
  have e := div_weight_D_eq z 1 f
  rw [one_smul] at e
  rw [e,dot_comm,← dot_mul,dot_comm,hitHess_weight]
  apply (hitHess_test (m:=2*2*(96*ε)) _ _).trans
  · linarith only [mul_nonneg hε (sq_nonneg (W (grad chart f)))]
  intro x r i j k l
  exact (ga.mul (symbol_gradient (a:=1) he hb hd hd'
    (fun y => by rw [map_one]; norm_num) (fun y p => by simpa using hε)
    (fun y p q => by simpa using hε) i j k l)).2 trivial x r

theorem top_weight_D_test (he : ε ≤ 1) (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε)
    (hΓ : ∀ x j, Cap x ((g z).G j) ε)
    (hΓ' : ∀ x r j, Cap x (dT chart r ((g z).G j)) ε)
    (ha : ∀ x, |eval x a| ≤ 2) (da : ∀ x k, |eval x (chart.d k a)| ≤ 2)
    (f : R) : |avg (a * dot (top (g z).G (gaugePart z f)) (grad chart f))| ≤
      32768*ε*W (grad chart f)^2 := by
  have hε := (abs_nonneg _).trans (hd 0 0 0 0)
  have ga : Bound True a 2 := ⟨ha,fun _ => da⟩
  have gc (j i u : I) : Bound True ((g z).G j i u) ε :=
    ⟨fun x => hΓ x j i u,fun _ x r => hΓ' x r j i u⟩
  rw [dot_comm,← dot_mul,dot_comm,top_weight_D_eq]
  apply (hitHess_test (m:=3*(2*ε*64)) _ _).trans
  · linarith only [mul_nonneg hε (sq_nonneg (W (grad chart f)))]
  intro x r i j k l
  exact (Bound.sum (fun u => (gc j i u).mul
    (Corrector.symbol ga (inverse_jet he hb hd) i u k l))).2 trivial x r

#print axioms div_weight_D_test
#print axioms div_D_weight_test
#print axioms top_weight_D_test

end ADM.Quantum.Motion.Moving
