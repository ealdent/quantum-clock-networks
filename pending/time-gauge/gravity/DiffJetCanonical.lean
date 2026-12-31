import DiffJetIteration
import DiffJetCoordinate

/-! # Actual formulas using just f, g and inverses of first derivatives -/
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

/-- Apply the finite iteration to the Taylor polynomial, using one linear inverse. -/
def reverseJet (k : ℕ) (f : E → F) (x : E) : F → E :=
  approx (cut k f x) x (fderiv ℝ f x).inverse k

theorem reverseJet_inverts (hf : ContDiffAt ℝ k f x) (hk : 1 ≤ k)
    (hi : (fderiv ℝ f x).IsInvertible) : Inverts k x f (reverseJet k f x) := by
  have hs : ContDiffAt ℝ k (cut k f x) x := (cut_smooth _ _ _).contDiffAt
  have e := cut_same hf
  have L : (fderiv ℝ f x).inverse.comp (fderiv ℝ (cut k f x) x) =
      ContinuousLinearMap.id ℝ E := by
    rw [e.first hk]
    ext z
    exact hi.inverse_apply_eq.mpr rfl
  have s : ContDiffAt ℝ k (reverseJet k f x) (cut k f x x) := approx_smooth hs _ _
  have h : ContDiffAt ℝ k (reverseJet k f x) (f x) := e.value ▸ s
  have hl : Same k x (reverseJet k f x ∘ cut k f x) id := approx_left hs L
  exact inverts_of_left hf h ((e.post s hs hf).symm.trans hl) hi hk

theorem Inverts.reverseJet_cut (a : Inverts k x f u) (hk : 1 ≤ k) :
    cut k (reverseJet k f x) (f x) = cut k u (f x) :=
  (reverseJet_inverts a.forward hk (a.invertible hk)).cut_eq a (.refl _ _ _)

/-- The local chart term computed without choosing a nonlinear inverse. -/
def localTerm (k n : ℕ) (f : E → F) (x : E) : E [×n]→L[ℝ] E :=
  frame k n f (reverseJet k f x) x

theorem Inverts.localTerm_eq (a : Inverts k x f u) (hk : 1 ≤ k) (n : ℕ) :
    localTerm k n f x = frame k n f u x := by
  unfold localTerm frame
  rw [a.reverseJet_cut hk]

/-- On a smooth map f, its n-jet suffices even for the uncorrected chart. -/
theorem localTerm_cut (hf : ContDiffAt ℝ n f x) (hk : 1 ≤ k) (lo : k ≤ n) :
    localTerm k n f x = localTerm k n (cut n f x) x := by
  have e := cut_same hf
  have h : reverseJet k (cut n f x) x = reverseJet k f x := by
    rw [reverseJet,reverseJet,(e.lower lo).cut_eq,e.first (hk.trans lo)]
  unfold localTerm frame
  rw [h,e.value]
  exact ((e.symm.post (cut_smooth _ _ _).contDiffAt hf (cut_smooth _ _ _).contDiffAt) n le_rfl)

/-- A correction expressed entirely by finite polynomials and linear inverses. -/
def displacement (k n : ℕ) (f : E → F) (g : F → G) (x : E) : E [×n]→L[ℝ] E :=
  correction k n f (reverseJet k f x) g (reverseJet k (g ∘ f) x) x

theorem displacement_eq (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (hi : (fderiv ℝ f x).IsInvertible) (hj : (fderiv ℝ g (f x)).IsInvertible)
    (hk : 1 ≤ k) (lo : k ≤ n) (le : n ≤ 2*k) :
    localTerm k n (g ∘ f) x - localTerm k n f x = displacement k n f g x := by
  have l : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast lo
  have d : 1 ≤ (n : WithTop ℕ∞) := by exact_mod_cast hk.trans lo
  have ig : (fderiv ℝ (g ∘ f) x).IsInvertible := by
    rw [fderiv_comp _ (hg.differentiableAt d) (hf.differentiableAt d)]
    exact hj.comp hi
  exact (reverseJet_inverts (hf.of_le l) hk hi).gain
    (reverseJet_inverts ((hg.comp _ hf).of_le l) hk ig) hf hg lo le

/-- This identity gives an explicit factorization through the k-jet of f and n-jet
of g. It needs no invertibility and uses no derivatives of f of order greater than k. -/
theorem displacement_cut (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ n g (f x))
    (hk : 1 ≤ k) (lo : k ≤ n) :
    displacement k n f g x = displacement k n (cut k f x) (cut n g (f x)) x := by
  have ef := cut_same hf
  have eg := cut_same hg
  have sf : ContDiffAt ℝ k (cut k f x) x := (cut_smooth _ _ _).contDiffAt
  have sg : ContDiffAt ℝ k (cut n g (f x)) (cut k f x x) := (cut_smooth _ _ _).contDiffAt
  have et := (eg.symm.lower lo).comp ef.symm (hg.of_le (by exact_mod_cast lo)) hf sg sf
  have h : reverseJet k (cut k f x) x = reverseJet k f x := by
    rw [reverseJet,reverseJet,ef.cut_eq,ef.first hk]
  have h' : reverseJet k (cut n g (f x) ∘ cut k f x) x = reverseJet k (g ∘ f) x := by
    rw [reverseJet,reverseJet,← et.cut_eq,← et.first hk]
  unfold displacement correction
  rw [h,h',ef.value,eg.value,eg.cut_eq,ef.cut_eq]

#print axioms reverseJet_inverts
#print axioms Inverts.reverseJet_cut
#print axioms Inverts.localTerm_eq
#print axioms localTerm_cut
#print axioms displacement_eq
#print axioms displacement_cut
end ADM.DiffJet
