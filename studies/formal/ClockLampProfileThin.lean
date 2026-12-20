import Formal.ClockLampProfileMoments

/-!
Apply positive support elimination to the augmented moments.
Every surviving time is an original time and no two survivors
coincide. Maximize the absolute response during elimination.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
open Stationary LampFrame
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable (R : Rule levels a A)

open scoped ComplexConjugate

theorem absolute (R : Rule levels a A) :
    amount (LampCut.delta B W R) =
      (∑ i, R.prob i * |signal B W a (R.time i)|) / 2 := by
  unfold amount
  simp only [factor,abs_mul,abs_of_pos (R.positive _)]

theorem same_bin {g : A → Fin (n+1)} (h : Separated R g z d)
    (p : 0 ≤ d) {i j : A} (t : R.time i = R.time j) : g i = g j := by
  rcases lt_trichotomy (g i) (g j) with e|e|e
  · linarith [h.2 i j e]
  · exact e
  linarith [h.2 j i e]

theorem thin (s : SymmetricOp K) {g : A → Fin (n+1)}
    (h : Separated R g z d) (p : 0 ≤ d) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rule levels a Y) (j : Y → Fin (n+1)),
      Fintype.card Y ≤ 745+n ∧ Function.Injective D.time ∧ Separated D j z d ∧
      collect j (LampCut.delta B W D) = collect g (LampCut.delta B W R) ∧
      amount (LampCut.delta B W R) ≤ amount (LampCut.delta B W D) := by
  let x := fun i => point B W a (R.time i) (g i)
  obtain ⟨Y,y,k,w,r,q,m,e⟩ := sparse _ x (fun _ => rfl)
    (fun i => |signal B W a (R.time i)|) R.prob R.positive le_rfl
  have v := congrArg Prod.snd m
  simp only [Prod.snd_sum,Prod.smul_snd,x,point,smul_eq_mul,mul_one,R.total] at v
  have c (j : labels) : ∑ i, (w i:ℂ) * rotation (gap a j) (R.time (k i)) = 0 := by
    have f := congrFun (congrArg (fun l => l.1.1) m) j
    simp only [Prod.fst_sum,Prod.smul_fst,sum_apply,Pi.smul_apply,Complex.real_smul,
      x,point,FiniteDial.point] at f
    exact f.trans (R.zero _ _ (ne_of_gt (mem_filter.mp (mem_sdiff.mp j.property).1).2))
  have l (i j : Fin 28) (b : i ≠ j) :
      ∑ t, (w t:ℂ) * rotation (a*(levels i-levels j)) (R.time (k t)) = 0 := by
    obtain ⟨u,t|t⟩ := all_gaps a i j b
    · rw [← t]; exact c u
    simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,t,neg_neg,map_zero] using
      congrArg (conj : ℂ → ℂ) (c u)
  let D : Rule levels a Y := ⟨R.time ∘ k,w,q,v,l⟩
  refine ⟨Y,y,D,g ∘ k,r.fintype_card_le_finrank.trans_eq (size n),?_,
    ⟨fun i => h.1 _,fun i j => h.2 _ _⟩,recover B W D s _ _ m,?_⟩
  · intro i j t
    apply r.injective
    change R.time (k i) = R.time (k j) at t
    simp only [Function.comp_apply,x,t,same_bin R h p t]
  rw [absolute,absolute]
  exact div_le_div_of_nonneg_right e (by norm_num)

end ClockNetwork.LampProfile
