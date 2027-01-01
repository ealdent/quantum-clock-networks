import TwoLeading

/-! # Evaluation on arbitrary pairs of signed profiles

The two positive channels are extended by polynomial identities.
The signed arguments serve to evaluate the cylinder polynomials only.
-/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight Wheeler.Poly
open Half (generator Low leading actual Positive)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1100000

variable {u : Interaction} (r : Independent u) {a : L}
  {x y v w : R} (hx : Positive x) (hy : Positive y) (hv : Positive v) (hw : Positive w)

def pairValue (hx : Positive x) (hy : Positive y) :=
  leading (r hx hy).choose

theorem pair_geo {f : R} (e : ofLabel a = ofLabel (generator bare f)) :
    pairValue r hx hy a = avg (f*x) := by
  rw [pairValue,lead_actual e,(r hx hy).choose_spec.1]

theorem pair_matter {f : R} (e : ofLabel a = ofLabel (generator u f)) :
    pairValue r hx hy a = avg (f*y) := by
  rw [pairValue,lead_actual e,(r hx hy).choose_spec.2]

theorem pair_low (h : Low a) : pairValue r hx hy a = 0 := Half.leading_low h _

theorem pair_line (ha : Admits u a) {t : ℝ} (ht : 0 < t) :
    pairValue r (Half.positive_ray hx hv ht) (Half.positive_ray hy hw ht) a =
      pairValue r hx hy a + t * pairValue r hv hw a := by
  rcases ha with (hl | ⟨f,e⟩) | (hl | ⟨f,e⟩)
  · rw [pair_low _ _ _ hl,pair_low _ _ _ hl,pair_low _ _ _ hl,mul_zero,add_zero]
  · rw [pair_geo _ _ _ e,pair_geo _ _ _ e,pair_geo _ _ _ e,mul_add,mul_smul_comm,
      map_add,map_smul,smul_eq_mul]
  · rw [pair_low _ _ _ hl,pair_low _ _ _ hl,pair_low _ _ _ hl,mul_zero,add_zero]
  · rw [pair_matter _ _ _ e,pair_matter _ _ _ e,pair_matter _ _ _ e,mul_add,mul_smul_comm,
      map_add,map_smul,smul_eq_mul]

open Polynomial

private theorem line_poly (p : Poly L) (hp : Uses (Admits u) p) :
    ∃ t : ℝ[X], (∀ c : ℝ, ∀ hc : 0 < c, t.eval c = ev
      (pairValue r (Half.positive_ray hx hv hc) (Half.positive_ray hy hw hc)) p) ∧
      t.eval (-1) = ev (fun a => pairValue r hx hy a - pairValue r hv hw a) p := by
  induction p with
  | lit c => exact ⟨C c,by simp,by simp⟩
  | atom a =>
    refine ⟨C (pairValue r hx hy a) + X * C (pairValue r hv hw a),fun c hc => ?_,?_⟩
    · simp only [eval_add,eval_C,eval_mul,eval_X,ev_atom]
      exact (pair_line r hx hy hv hw hp hc).symm
    · simp [sub_eq_add_neg]
  | add p q ih ik =>
    obtain ⟨a,ha,ea⟩ := ih hp.1
    obtain ⟨b,hb,eb⟩ := ik hp.2
    exact ⟨a+b,fun c hc => by rw [eval_add,ha c hc,hb c hc,ev_add],by rw [eval_add,ea,eb,ev_add]⟩
  | mul p q ih ik =>
    obtain ⟨a,ha,ea⟩ := ih hp.1
    obtain ⟨b,hb,eb⟩ := ik hp.2
    exact ⟨a*b,fun c hc => by rw [eval_mul,ha c hc,hb c hc,ev_mul],by rw [eval_mul,ea,eb,ev_mul]⟩

theorem difference_ok :
    Consistent (Admits u) (fun a => pairValue r hx hy a - pairValue r hv hw a) := by
  intro p q hp hq e
  obtain ⟨a,ha,ea⟩ := line_poly r hx hy hv hw p hp
  obtain ⟨b,hb,eb⟩ := line_poly r hx hy hv hw q hq
  have d : a = b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro t ht
    have ht' : 0 < t := ht
    change a.eval t = b.eval t
    rw [ha t ht',hb t ht']
    exact consistent u _ hp hq e
  rw [← ea,← eb,d]

#print axioms pair_geo
#print axioms pair_matter
#print axioms pair_line
#print axioms difference_ok
end ADM.Quantum.Two
