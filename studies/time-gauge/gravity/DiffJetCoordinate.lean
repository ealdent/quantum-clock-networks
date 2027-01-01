import DiffJetGain
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Centered polynomials and actual coefficients on affine lines -/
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

/-- Inverse coordinates for a displacement z from f(x), centered at x. -/
def P (k : ℕ) (f : E → F) (u : F → E) (x : E) (z : F) : E :=
  cut k u (f x) (f x + z) - x

theorem P_zero (a : Inverts k x f u) : P k f u x 0 = 0 := by
  rw [P,add_zero,(cut_same a.backward).value,a.value,sub_self]

theorem Same.sub_const (e : Same k x f f') (hf : ContDiffAt ℝ k f x)
    (hf' : ContDiffAt ℝ k f' x) (c : F) :
    Same k x (fun z => f z - c) (fun z => f' z - c) := by
  intro i hi
  simp only [sub_eq_add_neg]
  rw [iteratedFDeriv_add_apply' (hf.of_le (by exact_mod_cast hi)) contDiffAt_const,
    iteratedFDeriv_add_apply' (hf'.of_le (by exact_mod_cast hi)) contDiffAt_const,e i hi]

/-- The centered identity at zero in the displacement variable. -/
theorem Inverts.centered (a : Inverts k x f u) (b : Inverts k x (g ∘ f) v)
    (hg : ContDiffAt ℝ k g (f x)) :
    Same k 0 (fun z => P k (g ∘ f) v x (g (f x + z) - g (f x))) (P k f u x) := by
  have hv : ContDiffAt ℝ k (cut k v (g (f x)) ∘ g) (f x) :=
    (cut_smooth _ _ _).contDiffAt.comp _ hg
  have eq := (a.cancellation b hg).sub_const hv (cut_smooth _ _ _).contDiffAt x
  let T := fun z : F => f x + z
  have hT : ContDiffAt ℝ k T 0 := contDiffAt_const.add contDiffAt_id
  have ht : T 0 = f x := add_zero _
  have h₁ : ContDiffAt ℝ k (fun z => (cut k v (g (f x)) ∘ g) z - x) (T 0) := by
    rw [ht]; exact hv.sub contDiffAt_const
  have h₂ : ContDiffAt ℝ k (fun z => cut k u (f x) z - x) (T 0) :=
    (cut_smooth _ _ _).contDiffAt.sub contDiffAt_const
  have eq' : Same k (T 0) (fun z => (cut k v (g (f x)) ∘ g) z - x)
      (fun z => cut k u (f x) z - x) := by rw [ht]; exact eq
  simp only [P,Function.comp_apply,add_sub_cancel]
  exact eq'.pre h₁ h₂ hT

/-- The Fréchet derivative on a repeated input is the derivative on the affine line.
A pointwise smoothness hypothesis suffices by replacement with a Taylor polynomial. -/
theorem on_line (hf : ContDiffAt ℝ n f x) (w : E) :
    iteratedDeriv n (fun t : ℝ => f (x + t • w)) 0 =
      iteratedFDeriv ℝ n f x (fun _ => w) := by
  let l : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  let c := fun t : ℝ => x + t • w
  have c0 : c 0 = x := by simp [c]
  have hc : ContDiffAt ℝ n c 0 := contDiffAt_const.add l.contDiff.contDiffAt
  have h : Same n (c 0) f (cut n f x) := c0.symm ▸ (cut_same hf).symm
  have a : ContDiffAt ℝ n f (c 0) := c0.symm ▸ hf
  have s := h.pre a (cut_smooth _ _ _).contDiffAt hc
  change iteratedFDeriv ℝ n (f ∘ c) 0 (fun _ => 1) = _
  rw [s n le_rfl]
  have smooth : ContDiff ℝ n (fun y => cut n f x (x + y)) :=
    (cut_smooth _ _ _).comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ n ((fun y => cut n f x (x + y)) ∘ l) 0 (fun _ => 1) = _
  rw [l.iteratedFDeriv_comp_right smooth 0 le_rfl,iteratedFDeriv_comp_add_left,
    map_zero,add_zero,cut_same hf n le_rfl,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [l]

/-- The ordinary Taylor coefficient, defined for differentiable curves without a convergence claim. -/
def coeff (n : ℕ) (h : ℝ → E) : E := (n.factorial : ℝ)⁻¹ • iteratedDeriv n h 0

def axis (k n : ℕ) (f : E → F) (u : F → E) (x w : E) : E :=
  (n.factorial : ℝ) • coeff n (fun t : ℝ => P k f u x (f (x + t • w) - f x))

theorem axis_eq (k : ℕ) (hf : ContDiffAt ℝ n f x) (u : F → E) (w : E) (hn : n ≠ 0) :
    axis k n f u x w = frame k n f u x (fun _ => w) := by
  have hs : ContDiffAt ℝ n (cut k u (f x) ∘ f) x := (cut_smooth _ _ _).contDiffAt.comp _ hf
  have hline : ContDiffAt ℝ n (fun t : ℝ => (cut k u (f x) ∘ f) (x + t • w)) 0 :=
    by
      have hs' : ContDiffAt ℝ n (cut k u (f x) ∘ f) (x + (0:ℝ) • w) := by simpa using hs
      exact hs'.comp (f := fun t : ℝ => x + t • w) 0
        (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hz : iteratedDeriv n (fun _ : ℝ => x) 0 = 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_const_of_ne hn]; rfl
  unfold axis coeff P
  simp only [add_sub_cancel]
  rw [smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero),one_smul]
  change iteratedDeriv n ((fun t : ℝ => (cut k u (f x) ∘ f) (x + t • w)) -
    (fun _ => x)) 0 = _
  rw [iteratedDeriv_sub hline contDiffAt_const,hz,sub_zero,on_line hs]
  rfl

theorem Inverts.axis_gain (a : Inverts k x f u) (b : Inverts k x (g ∘ f) v)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x)) (lo : k ≤ n)
    (hi : n ≤ 2*k) (hn : n ≠ 0) (w : E) :
    axis k n (g ∘ f) v x w - axis k n f u x w = correction k n f u g v x (fun _ => w) := by
  rw [axis_eq _ (hg.comp _ hf) _ _ hn,axis_eq _ hf _ _ hn,← a.gain b hf hg lo hi]
  rfl

#print axioms P_zero
#print axioms Inverts.centered
#print axioms on_line
#print axioms axis_eq
#print axioms Inverts.axis_gain
end ADM.DiffJet
