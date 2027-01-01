import TorusMovingCancelParts
import TorusMovingCancelJet

/-! # Norm and secant estimates at fixed scalar test

The two weights and two metric jets may vary independently. None of the
bounds sees a third derivative of the scalar corrector. -/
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

theorem div_weight_D (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε)
    (ha : ∀ x, |eval x a| ≤ 2) (da : ∀ x k, |eval x (chart.d k a)| ≤ ε)
    (f : R) : W (divT chart (a • gaugePart z f)) ≤ 4096*ε*M (hess f) := by
  have he := (abs_nonneg _).trans (da 0 0)
  have ga : Bound False a 2 := ⟨ha,fun h => False.elim h⟩
  have gb (i j : I) : Bound False ((g z).b i j) 2 :=
    ⟨fun x => hb x i j,fun h => False.elim h⟩
  rw [div_weight_D_eq]
  apply (hitHess_norm (m:=96*ε) _ _).trans
  · linarith only [mul_nonneg he (M_nonneg (hess f))]
  intro x i j k l
  exact (Corrector.symbol_d (r:=i) ga gb
    ⟨fun y => da y i,fun h => False.elim h⟩
    (fun m n => ⟨fun y => hd y i m n,fun h => False.elim h⟩) i j k l).1 x

theorem div_D (hb : ∀ x, Cap x (g z).b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) ε) (f : R) :
    W (divT chart (gaugePart z f)) ≤ 4096*ε*M (hess f) := by
  have he := (abs_nonneg _).trans (hd 0 0 0 0)
  have h := div_weight_D (a:=1) hb hd (fun x => by rw [map_one]; norm_num)
    (fun x k => by simpa using he) f
  rwa [one_smul] at h

theorem div_weight_D_diff
    (hb : ∀ x, Cap x (g z).b 2) (hb' : ∀ x, Cap x (g z').b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) 2)
    (hd' : ∀ x k, Cap x (dT chart k (g z').b) 2)
    (hc : ∀ x, Cap x ((g z').b - (g z).b) δ)
    (hc' : ∀ x k, Cap x (dT chart k ((g z').b - (g z).b)) δ)
    (ha' : ∀ x, |eval x a'| ≤ 2) (da' : ∀ x k, |eval x (chart.d k a')| ≤ 2)
    (hv : ∀ x, |eval x (a'-a)| ≤ δ)
    (hv' : ∀ x k, |eval x (chart.d k (a'-a))| ≤ δ) (f : R) :
    W (divT chart (a' • gaugePart z' f - a • gaugePart z f)) ≤
      4096*δ*M (hess f) := by
  have he := (abs_nonneg _).trans (hv 0)
  have ga : Bound True a' 2 := ⟨ha',fun _ => da'⟩
  have gb (i j : I) : Bound True ((g z).b i j) 2 :=
    ⟨fun x => hb x i j,fun _ x k => hd x k i j⟩
  have gb' (i j : I) : Bound True ((g z').b i j) 2 :=
    ⟨fun x => hb' x i j,fun _ x k => hd' x k i j⟩
  have gc (i j : I) : Bound True ((g z').b i j - (g z).b i j) δ :=
    ⟨fun x => hc x i j,fun _ x k => hc' x k i j⟩
  have e (S T : Tensor R) : divT chart (S-T) = divT chart S - divT chart T := by
    funext i
    simp only [divT,Pi.sub_apply,map_sub,sum_sub_distrib]
  rw [e,div_weight_D_eq,div_weight_D_eq,hitHess_sub]
  apply (hitHess_norm (m:=96*δ) _ _).trans
  · linarith only [mul_nonneg he (M_nonneg (hess f))]
  intro x i j k l
  rw [← map_sub]
  exact (Corrector.symbol_diff ga gb gb' ⟨hv,fun _ => hv'⟩ gc i j k l).2 trivial x i

theorem div_D_diff
    (hb : ∀ x, Cap x (g z).b 2) (hb' : ∀ x, Cap x (g z').b 2)
    (hd : ∀ x k, Cap x (dT chart k (g z).b) 2)
    (hd' : ∀ x k, Cap x (dT chart k (g z').b) 2)
    (hc : ∀ x, Cap x ((g z').b - (g z).b) δ)
    (hc' : ∀ x k, Cap x (dT chart k ((g z').b - (g z).b)) δ) (f : R) :
    W (divT chart (gaugePart z' f - gaugePart z f)) ≤ 4096*δ*M (hess f) := by
  have he := (abs_nonneg _).trans (hc 0 0 0)
  have h := div_weight_D_diff (a:=1) (a':=1) hb hb' hd hd' hc hc'
    (fun x => by rw [map_one]; norm_num) (fun x k => by simp)
    (fun x => by simpa using he) (fun x k => by simpa using he) f
  rwa [one_smul,one_smul] at h

#print axioms div_weight_D
#print axioms div_D
#print axioms div_weight_D_diff
#print axioms div_D_diff

end ADM.Quantum.Motion.Moving
