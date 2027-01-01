import DiffJetPolynomial
import Mathlib.Topology.OpenPartialHomeomorph

/-! # Inversion of multivariate jets and cancellation before substitution -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {k m n : ℕ} {x : E} {f f' : E → F} {g g' : F → G} {u u' : F → E} {v v' : G → E}

/-- Two-sided inversion through order k at the indicated base point. -/
structure Inverts (k : ℕ) (x : E) (f : E → F) (u : F → E) : Prop where
  forward : ContDiffAt ℝ k f x
  backward : ContDiffAt ℝ k u (f x)
  left : Same k x (u ∘ f) id
  right : Same k (f x) (f ∘ u) id

theorem Inverts.of_local (hf : ContDiffAt ℝ k f x) (hu : ContDiffAt ℝ k u (f x))
    (hl : u ∘ f =ᶠ[𝓝 x] id) (hr : f ∘ u =ᶠ[𝓝 (f x)] id) :
    Inverts k x f u := ⟨hf,hu,.local_eq hl k,.local_eq hr k⟩

theorem Inverts.of_open (e : OpenPartialHomeomorph E F) (hx : x ∈ e.source)
    (hf : ContDiffAt ℝ k e x) (hu : ContDiffAt ℝ k e.symm (e x)) :
    Inverts k x e e.symm :=
  .of_local hf hu (e.eventually_left_inverse hx) (e.eventually_right_inverse' hx)

theorem Inverts.value (a : Inverts k x f u) : u (f x) = x := a.left.value

theorem Inverts.lower (a : Inverts k x f u) (hm : m ≤ k) : Inverts m x f u :=
  ⟨a.forward.of_le (by exact_mod_cast hm),a.backward.of_le (by exact_mod_cast hm),
    a.left.lower hm,a.right.lower hm⟩

/-- A right inverse determines every left inverse, already at the level of jets. -/
theorem Inverts.unique (a : Inverts k x f u) (hb : ContDiffAt ℝ k u' (f x))
    (hl : Same k x (u' ∘ f) id) : Same k (f x) u' u := by
  have hfo : ContDiffAt ℝ k f (u (f x)) := by rw [a.value]; exact a.forward
  have bh : ContDiffAt ℝ k u' ((f ∘ u) (f x)) := by rw [a.right.value]; exact hb
  have t : Same k (f x) (u' ∘ (f ∘ u)) (u' ∘ id) :=
    (Same.refl _ _ u').comp a.right bh (hfo.comp _ a.backward) hb contDiffAt_id
  have t' : Same k (f x) ((u' ∘ f) ∘ u) (id ∘ u) :=
    (show Same k (u (f x)) (u' ∘ f) id by rw [a.value]; exact hl).comp
      (Same.refl _ _ u) (bh.comp (u (f x)) (f := f) hfo) a.backward contDiffAt_id a.backward
  exact t.symm.trans t'

theorem Inverts.same (a : Inverts k x f u) (b : Inverts k x f' u') (hf : Same k x f f') :
    Same k (f x) u' u := by
  have h : ContDiffAt ℝ k u' (f x) := by rw [hf.value]; exact b.backward
  apply a.unique h
  exact ((Same.refl _ _ u').comp hf h a.forward b.backward b.forward).trans b.left

theorem Inverts.cut_eq (a : Inverts k x f u) (b : Inverts k x f' u') (hf : Same k x f f') :
    cut k u (f x) = cut k u' (f' x) := by
  rw [← hf.value]
  exact (a.same b hf).symm.cut_eq

theorem Inverts.cancel (a : Inverts k x f u) (b : Inverts k x (g ∘ f) v)
    (hg : ContDiffAt ℝ k g (f x)) : Same k (f x) (v ∘ g) u :=
  a.unique (b.backward.comp (f x) (f := g) hg) b.left

/-- The two inverse Taylor polynomials cancel through order k after the outer change g. -/
theorem Inverts.cancellation (a : Inverts k x f u) (b : Inverts k x (g ∘ f) v)
    (hg : ContDiffAt ℝ k g (f x)) :
    Same k (f x) (cut k v (g (f x)) ∘ g) (cut k u (f x)) :=
  ((cut_same b.backward).comp (f := g) (x := f x) (Same.refl _ _ g) (cut_smooth _ _ _).contDiffAt hg
    b.backward hg).trans ((a.cancel b hg).trans (cut_same a.backward).symm)

#print axioms Inverts.of_open
#print axioms Inverts.unique
#print axioms Inverts.cut_eq
#print axioms Inverts.cancellation
end ADM.DiffJet
