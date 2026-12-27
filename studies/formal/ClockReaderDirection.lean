import Formal.ClockMirrorOrbit

/-!
The phase-sensitive readout distinguishes n conditional states.
Complex conjugation reverses its labels. Thus it respects reversal
as a transformation on outcomes, without fixing each effect.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Readout

theorem conjugate_dot {X : Type} [Fintype X] (u v : X → ℂ) :
    dot (fun x => conj (u x)) (fun x => conj (v x)) = conj (dot u v) := by
  simp only [dot,map_sum,map_mul]

variable (e : (n:ZMod q) ≠ 0)

theorem real_bright :
    (fun x => conj ((common e).h x)) = (common e).h := by
  funext x
  change conj (half * travel false n q x + half * travel true n q x) =
    half * travel false n q x + half * travel true n q x
  rw [map_add,map_mul,map_mul,real_half,← reverse_travel false x e,← reverse_travel true x e]
  exact add_comm ..

theorem reflected (t : ZMod n) (u v : Wave n q) :
    (reader e).effect (-t) (fun x => conj (u x)) (fun x => conj (v x)) =
      conj ((reader e).effect t u v) := by
  have g : (fun x => conj ((common e).g x)) = (common e).g :=
    funext fun x => real_rest x e
  change pairForm (common e) (-t) _ _ = conj (pairForm (common e) t u v)
  have a := conjugate_dot u (common e).g
  have b := conjugate_dot u (common e).h
  have c := conjugate_dot (common e).g v
  have d := conjugate_dot (common e).h v
  rw [g] at a c
  rw [real_bright] at b d
  rw [pairForm,pairForm,phase_neg,conjugate_dot,a,b,c,d]
  simp only [map_div₀,map_natCast,map_add,map_mul]

omit [Fact (2 < n)] in
theorem peak (t j : ZMod n) : commonLaw t j = commonLaw j j ↔ t = j := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  rw [commonLaw,commonLaw,sub_self,phase_zero,Complex.one_re,
    div_left_inj' (by exact_mod_cast NeZero.ne n)] at h
  have z : phase false (t-j) = 1 := by
    have k : Complex.normSq (1-phase false (t-j)) = 0 := by
      rw [Complex.normSq_sub,phase_unit,map_one,one_mul,Complex.conj_re]; linarith
    exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp k)).symm
  exact sub_eq_zero.mp (ZMod.injective_stdAddChar (z.trans ZMod.stdAddChar.map_zero_eq_one.symm))

include e
theorem all_readings (p : ℝ) : Function.Injective (decoded (n:=n) p q) := by
  intro t j d
  apply (peak t j).mp
  apply Complex.ofReal_injective
  rw [← shared_read p t j e,← shared_read p j j e,d]

theorem real_obstruction (P : Meter n (Basis n q)) (r : P.RealEffects)
    (c : ZMod n → ℝ) (h : Follows (symmetricRead P c)) :
    ¬ Function.Injective (symmetricRead P c) := by
  obtain ⟨A,B,d⟩ := at_most_two e P r c h
  intro k
  let f : ZMod n → Bool := fun t => decide (symmetricRead P c t = A)
  have j : Function.Injective f := by
    intro i t eq
    apply k
    simp only [f,decide_eq_decide] at eq
    by_cases p : symmetricRead P c i = A
    · exact p.trans (eq.mp p).symm
    exact ((d i).resolve_left p).trans ((d t).resolve_left (mt eq.mpr p)).symm
  have a := Fintype.card_le_of_injective f j
  rw [ZMod.card,Fintype.card_bool] at a
  exact (Fact.out : 2 < n).not_ge a

end ClockNetwork.Resonance
