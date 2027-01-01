import DiffJetInverse

/-! # A finite formula for the diffeomorphism chart increment -/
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

theorem Same.post (hf : Same k x f f') (a : ContDiffAt ℝ k g (f x))
    (b : ContDiffAt ℝ k f x) (b' : ContDiffAt ℝ k f' x) :
    Same k x (g ∘ f) (g ∘ f') :=
  (Same.refl _ _ g).comp hf a b (hf.value ▸ a) b'

theorem Same.pre (hg : Same k (f x) g g') (a : ContDiffAt ℝ k g (f x))
    (a' : ContDiffAt ℝ k g' (f x)) (b : ContDiffAt ℝ k f x) :
    Same k x (g ∘ f) (g' ∘ f) :=
  hg.comp (Same.refl _ _ f) a b a' b

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {y : D} {d d' : D → F}

/-- Substitution of a multivariate increment. Only its jet through order k matters.
The terms are evaluated at absolute points with d(y) = f(x). -/
theorem Inverts.substitute (a : Inverts k x f u) (b : Inverts k x (g ∘ f) v)
    (hg : ContDiffAt ℝ n g (f x)) (hd : ContDiffAt ℝ n d y) (hd' : ContDiffAt ℝ n d' y)
    (e : d y = f x) (h : Same k y d d') (lo : k ≤ n) (hi : n ≤ 2*k) :
    iteratedFDeriv ℝ n ((cut k v (g (f x)) ∘ g) ∘ d) y -
        iteratedFDeriv ℝ n (cut k u (f x) ∘ d) y =
    iteratedFDeriv ℝ n ((cut k v (g (f x)) ∘ cut n g (f x)) ∘ d') y -
        iteratedFDeriv ℝ n (cut k u (f x) ∘ d') y := by
  have vs : ContDiffAt ℝ n (cut k v (g (f x))) (g (f x)) := (cut_smooth _ _ _).contDiffAt
  have Dg : ContDiffAt ℝ n (cut k v (g (f x)) ∘ g) (f x) := vs.comp _ hg
  have eq := a.cancellation b (hg.of_le (by exact_mod_cast lo))
  have eq' := (cut_same hg).symm.post vs hg (cut_smooth _ _ _).contDiffAt
  have tr : Same n (d' y) (cut k v (g (f x)) ∘ g) (cut k v (g (f x)) ∘ cut n g (f x)) := by
    rw [← h.value,e]; exact eq'
  have smooth : ContDiffAt ℝ n (cut k v (g (f x)) ∘ g) (d' y) := by
    rw [← h.value,e]; exact Dg
  rw [(tr.pre smooth ((cut_smooth _ _ _).comp (cut_smooth _ _ _)).contDiffAt hd') n le_rfl
    |>.symm]
  apply gain _ h _ (cut_smooth _ _ _).contDiffAt hd hd' hi
  · rw [e]; exact eq
  · rw [e]; exact Dg

/-- Normalized pointwise n-th derivative in the truncated inverse coordinate. -/
def frame (k n : ℕ) (f : E → F) (u : F → E) (x : E) : E [×n]→L[ℝ] E :=
  iteratedFDeriv ℝ n (cut k u (f x) ∘ f) x

/-- Polynomial expression for the change. Each input appears only via the displayed cuts. -/
def correction (k n : ℕ) (f : E → F) (u : F → E) (g : F → G) (v : G → E) (x : E) :
    E [×n]→L[ℝ] E :=
  iteratedFDeriv ℝ n ((cut k v (g (f x)) ∘ cut n g (f x)) ∘ cut k f x) x -
  iteratedFDeriv ℝ n (cut k u (f x) ∘ cut k f x) x

theorem Inverts.gain (a : Inverts k x f u) (b : Inverts k x (g ∘ f) v)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x)) (lo : k ≤ n) (hi : n ≤ 2*k) :
    frame k n (g ∘ f) v x - frame k n f u x = correction k n f u g v x :=
  a.substitute b hg hf (cut_smooth _ _ _).contDiffAt rfl (cut_same a.forward).symm lo hi

/-- The chart difference factors through jets of f and g alone.
The jets of their inverses are forced, even if chosen independently. -/
theorem Inverts.depends (a : Inverts k x f u) (b : Inverts k x (g ∘ f) v)
    (a' : Inverts k x f' u') (b' : Inverts k x (g' ∘ f') v')
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (hf' : ContDiffAt ℝ n f' x) (hg' : ContDiffAt ℝ n g' (f' x))
    (ef : Same k x f f') (eg : Same n (f x) g g') (lo : k ≤ n) (hi : n ≤ 2*k) :
    frame k n (g ∘ f) v x - frame k n f u x =
    frame k n (g' ∘ f') v' x - frame k n f' u' x := by
  have et := (eg.lower lo).comp ef (hg.of_le (by exact_mod_cast lo)) a.forward
    (hg'.of_le (by exact_mod_cast lo)) a'.forward
  have ev : cut k v (g (f x)) = cut k v' (g' (f' x)) := b.cut_eq b' et
  rw [a.gain b hf hg lo hi,a'.gain b' hf' hg' lo hi]
  unfold correction
  rw [ev,a.cut_eq a' ef,ef.cut_eq,eg.cut_eq,ef.value]

#print axioms Inverts.substitute
#print axioms Inverts.gain
#print axioms Inverts.depends
end ADM.DiffJet
