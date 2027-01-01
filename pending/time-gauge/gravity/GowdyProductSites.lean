import GowdyProductLift

/-! # Finite products and one-site operations -/
noncomputable section
namespace ADM.Gowdy.Product
open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def change (s : Finset ℕ) (U : ℕ → Op H) {h : Vacuum H} (f : Word h) : Word h :=
  ⟨fun i => if i ∈ s then U i (f.val i) else f.val i, by
    refine ⟨max (s.sup id + 1) (level f),fun i hi => ?_⟩
    have hn : i ∉ s := by
      intro hm
      have hs : i ≤ s.sup id := Finset.le_sup (f := id) hm
      exact (Nat.not_succ_le_self _) ((le_max_left _ _).trans (hi.trans hs))
    dsimp only
    rw [if_neg hn,after_level f i ((le_max_right _ _).trans hi)]⟩

theorem change_apply (s : Finset ℕ) (U : ℕ → Op H) {h : Vacuum H}
    (f : Word h) (i : ℕ) :
    (change s U f).val i = if i ∈ s then U i (f.val i) else f.val i := rfl

theorem change_preserves (h : Vacuum H) (s : Finset ℕ) (U : ℕ → Op H) :
    Preserves (h := h) (change s U) := by
  intro f g
  let N := max (s.sup id + 1) (max (level f) (level g))
  have hn (i : ℕ) (hi : N ≤ i) : i ∉ s := by
    intro hm
    have hs : i ≤ s.sup id := Finset.le_sup (f := id) hm
    exact (Nat.not_succ_le_self _) ((le_max_left _ _).trans (hi.trans hs))
  have hf (i : ℕ) (hi : N ≤ i) := after_level f i
    ((le_max_left _ (level g)).trans ((le_max_right _ _).trans hi))
  have hg (i : ℕ) (hi : N ≤ i) := after_level g i
    ((le_max_right (level f) _).trans ((le_max_right _ _).trans hi))
  rw [kernel_eq f g hf hg, kernel_eq _ _ (N := N)
    (fun i hi => by rw [change_apply,if_neg (hn i hi),hf i hi])
    (fun i hi => by rw [change_apply,if_neg (hn i hi),hg i hi])]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp only [change_apply,hi,if_true,if_false,
    LinearIsometryEquiv.inner_map_map]

def inverse (U : ℕ → Op H) : ℕ → Op H := fun i => (U i).symm

theorem change_inverse (h : Vacuum H) (s : Finset ℕ) (U : ℕ → Op H) :
    Function.LeftInverse (change s (inverse U) (h := h)) (change s U) := by
  intro f
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ s <;> simp [change_apply,hi,inverse]

def finite (h : Vacuum H) (s : Finset ℕ) (U : ℕ → Op H) : Op (Space h) :=
  realize (change_preserves h s U) (change_preserves h s (inverse U))
    (change_inverse h s (inverse U)) (change_inverse h s U)

theorem finite_ket (h : Vacuum H) (s : Finset ℕ) (U : ℕ → Op H) (f : Word h) :
    finite h s U (ket f) = ket (change s U f) :=
  (change_preserves h s U).action_ket f

theorem finite_symm (h : Vacuum H) (s : Finset ℕ) (U : ℕ → Op H) :
    (finite h s U).symm = finite h s (inverse U) := by
  apply ket_ext
  intro f
  apply (finite h s U).injective
  rw [LinearIsometryEquiv.apply_symm_apply, finite_ket, finite_ket]
  exact congrArg ket (change_inverse h s (inverse U) f).symm

def cutoff (h : Vacuum H) (U : ℕ → Op H) (N : ℕ) : Op (Space h) :=
  finite h (Finset.range N) U

def site (h : Vacuum H) (i : ℕ) (W : Op H) : Op (Space h) :=
  finite h {i} (fun _ => W)

theorem cutoff_ket (h : Vacuum H) (U : ℕ → Op H) (N : ℕ) (f : Word h) :
    cutoff h U N (ket f) = ket (change (Finset.range N) U f) := finite_ket _ _ _ _

theorem site_ket (h : Vacuum H) (i : ℕ) (W : Op H) (f : Word h) :
    site h i W (ket f) = ket (change {i} (fun _ => W) f) := finite_ket _ _ _ _

theorem cutoff_symm (h : Vacuum H) (U : ℕ → Op H) (N : ℕ) :
    (cutoff h U N).symm = cutoff h (inverse U) N := finite_symm _ _ _

theorem finite_site (h : Vacuum H) (U : ℕ → Op H) (i : ℕ) (W W' : Op H)
    (hw : ∀ x, U i (W x) = W' (U i x)) (s : Finset ℕ) (hi : i ∈ s) (x : Space h) :
    finite h s U (site h i W x) = site h i W' (finite h s U x) := by
  have he : (site h i W).trans (finite h s U) = (finite h s U).trans (site h i W') := by
    apply ket_ext
    intro f
    rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,site_ket,finite_ket,
      finite_ket,site_ket]
    apply congrArg ket
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst j
      simp [change_apply,hi,hw]
    · simp [change_apply,hj]
  exact DFunLike.congr_fun he x

theorem site_commute (h : Vacuum H) {i j : ℕ} (hij : i ≠ j) (W W' : Op H) (x : Space h) :
    site h i W (site h j W' x) = site h j W' (site h i W x) := by
  have he : (site h j W').trans (site h i W) = (site h i W).trans (site h j W') := by
    apply ket_ext
    intro f
    simp only [LinearIsometryEquiv.trans_apply,site_ket]
    apply congrArg ket
    apply Subtype.ext
    funext n
    by_cases hn : n = i
    · subst n
      simp [change_apply,hij]
    · simp [change_apply,hn]
  exact DFunLike.congr_fun he x

#print axioms finite
#print axioms cutoff_symm
#print axioms finite_site
#print axioms site_commute
end ADM.Gowdy.Product
