import FrozenDegree
import MetricDomain

/-! # An intrinsic filtration of complex test functions

A function has order below k if the k-th frozen derivative vanishes
at every configuration and in every list of directions. This condition
is independent of presentation. All functions in a finite-dimensional
space have a common bound.
-/
noncomputable section
namespace Wheeler

theorem Poly.iter_scale {L : Type} (F : Poly L) (r : ℝ) (xs : List (L → ℝ)) (x : L → ℝ) :
    Poly.ev x (Poly.iter xs (.mul (.lit r) F)) = r * Poly.ev x (Poly.iter xs F) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have h := Poly.freeze_deriv x y (Poly.iter ys (.mul (.lit r) F))
    simp_rw [ih] at h
    exact h.unique ((Poly.freeze_deriv x y (Poly.iter ys F)).const_mul r)

namespace Calculus
open Poly Domain
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]

def Below (C : Calculus Q L V P) (k : ℕ) (F : Poly L) : Prop :=
  ∀ q (vs : List V), vs.length = k → C.val q (C.frozen q vs F) = 0

variable {C : Calculus Q L V P} {k m : ℕ} {F G : Poly L}

theorem Below.add (h : C.Below k F) (j : C.Below k G) : C.Below k (.add F G) := by
  intro q vs len
  rw [C.frozen_add]
  exact (congrArg₂ (· + ·) (h q vs len) (j q vs len)).trans (add_zero _)

theorem Below.scale (h : C.Below k F) (r : ℝ) : C.Below k (.mul (.lit r) F) := by
  intro q vs len
  exact (iter_scale F r _ _).trans (mul_eq_zero_of_right r (h q vs len))

theorem Below.mono (h : C.Below k F) (d : C.Locality) (le : k ≤ m) : C.Below m F := by
  induction le with
  | refl => exact h
  | step _ ih => exact d.zero_next ih


theorem Locality.frozen_congr (d : C.Locality) (h : ∀ q, C.val q F = C.val q G)
    (q : Q) (vs : List V) :
    C.val q (C.frozen q vs F) = C.val q (C.frozen q vs G) := by
  have hz : ∀ y, C.val y (.add F (.mul (.lit (-1)) G)) = 0 := by
    intro y
    change C.val y F + -1 * C.val y G = 0
    rw [h]
    ring
  have he := d.zero_frozen hz q vs
  rw [C.frozen_add] at he
  unfold val frozen at he
  rw [ev_add, iter_scale, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at he
  exact he

theorem Below.congr (h : C.Below k F) (d : C.Locality)
    (he : ∀ q, C.val q F = C.val q G) : C.Below k G := by
  intro q vs len
  rw [← d.frozen_congr he]
  exact h q vs len

def layer (C : Calculus Q L V P) (k : ℕ) : Submodule ℂ (Wave C.value) where
  carrier := {f | ∃ a b, f = wave C.value a b ∧ C.Below k a ∧ C.Below k b}
  zero_mem' := by
    have hz : C.Below k (lit 0) := by
      intro q vs _
      simp only [val, frozen, iter_zero, ev_lit]
    exact ⟨_,_,Subtype.ext (funext fun q => by simp [wave, amp]),hz,hz⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl,ha,hb⟩ ⟨c,e,rfl,hc,he⟩
    exact ⟨_,_,Subtype.ext (amp_add _ a b c e).symm,ha.add hc,hb.add he⟩
  smul_mem' := by
    rintro t _ ⟨a,b,rfl,ha,hb⟩
    exact ⟨_,_,Subtype.ext (amp_scale _ t a b).symm,
      (ha.scale _).add (hb.scale _),(ha.scale _).add (hb.scale _)⟩


theorem Locality.mem_layer (d : C.Locality) :
    wave C.value F G ∈ C.layer k ↔ C.Below k F ∧ C.Below k G := by
  constructor
  · rintro ⟨a,b,e,ha,hb⟩
    have h := amp_inj C.value (a := a) (b := b) (c := F) (d := G) (congrArg Subtype.val e.symm)
    exact ⟨ha.congr d h.1,hb.congr d h.2⟩
  · exact fun h => ⟨F,G,rfl,h⟩

theorem Locality.layer_mono (d : C.Locality) : Monotone C.layer := by
  rintro i j hij f ⟨a,b,rfl,h,g⟩
  exact ⟨_,_,rfl,h.mono d hij,g.mono d hij⟩

theorem layer_zero (C : Calculus Q L V P) : C.layer 0 = ⊥ := by
  apply bot_unique
  rintro f ⟨a,b,rfl,h,g⟩
  change wave C.value a b = 0
  apply Subtype.ext
  funext q
  have ha : ev (C.value q) a = 0 := h q [] rfl
  have hb : ev (C.value q) b = 0 := g q [] rfl
  simp [wave, amp, ha, hb]

theorem Locality.exhaust (d : C.Locality) (f : Wave C.value) : ∃ n, f ∈ C.layer n := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ f
  obtain ⟨j,hj⟩ := C.degree_bound a
  obtain ⟨k,hk⟩ := C.degree_bound b
  exact ⟨max j k, _, _, rfl, Below.mono hj d (le_max_left _ _), Below.mono hk d (le_max_right _ _)⟩

theorem Locality.finite_layer (d : C.Locality) (W : Submodule ℂ (Wave C.value))
    (hw : W.FG) : ∃ n, W ≤ C.layer n := by
  obtain ⟨m,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hw
  choose b hb using fun i : Fin m => d.exhaust (s i)
  refine ⟨Finset.univ.sup b, ?_⟩
  rw [← hs, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact d.layer_mono (Finset.le_sup (Finset.mem_univ i)) (hb i)

#print axioms Locality.frozen_congr
#print axioms Locality.mem_layer
#print axioms layer_zero
#print axioms Locality.finite_layer
end Calculus
end Wheeler
