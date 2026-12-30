import BargmannTwist

/-! # Selection by diagonal characters at the origin -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type}

variable {a : ι → ℂ} {w v : List (Label ι)}

theorem char_append (a : ι → ℂ) (v w : List (Label ι)) :
    char a (v ++ w) = char a v * char a w := by simp [char]

theorem char_perm (a : ι → ℂ) (hp : w.Perm v) : char a w = char a v :=
  (hp.map _).prod_eq

theorem char_flip (a : ι → ℂ) (w : List (Label ι)) :
    char a (w.map flip) = conj (char a w) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rcases l with ⟨i,b⟩
    cases b <;> simp [flip,ih]

theorem char_norm (ha : ∀ i, ‖a i‖ = 1) (w : List (Label ι)) : ‖char a w‖ = 1 := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [char_cons,norm_mul,ih,mul_one]
    split <;> simp [ha]

theorem char_replicate (a : ι → ℂ) (i : ι) (b : Bool) (n : ℕ) :
    char a (List.replicate n (i,b)) = (if b then conj (a i) else a i)^n := by
  simp [char]

variable [Fintype ι] [DecidableEq ι] {s : ℝ} {f : Phase ι → ℂ}

theorem jet_twist_origin (a : ι → ℂ) (w : List (Label ι)) (hf : ContDiffAt ℝ ∞ f (origin s)) :
    jet w (f ∘ twist a) (origin s) = char a w * jet w f (origin s) := by
  rw [jet_twist a w (by rwa [twist_origin]),twist_origin]

theorem selection_weight {b : ℂ} (hf : ContDiffAt ℝ w.length f (origin s))
    (hinv : f ∘ twist a =ᶠ[𝓝 (origin s)] (fun y => b * f y))
    (hne : char a w ≠ b) : jet w f (origin s) = 0 := by
  have he := jet_congr_at w hinv
  rw [jet_twist_fin a w (by rwa [twist_origin]),twist_origin,jet_const_mul_fin w b hf] at he
  exact (mul_eq_zero.mp (by rw [sub_mul,he,sub_self] :
    (char a w-b) * jet w f (origin s) = 0)).resolve_left (sub_ne_zero.mpr hne)

theorem selection_fin (hf : ContDiffAt ℝ w.length f (origin s))
    (hinv : f ∘ twist a =ᶠ[𝓝 (origin s)] f) (hne : char a w ≠ 1) :
    jet w f (origin s) = 0 :=
  selection_weight hf (by simpa using hinv) hne

theorem selection (hf : ContDiffAt ℝ ∞ f (origin s))
    (hinv : f ∘ twist a =ᶠ[𝓝 (origin s)] f) (hne : char a w ≠ 1) :
    jet w f (origin s) = 0 :=
  selection_fin (contDiffAt_infty.mp hf _) hinv hne

theorem selected (hf : ContDiffAt ℝ ∞ f (origin s))
    (hinv : f ∘ twist a =ᶠ[𝓝 (origin s)] f) (hnz : jet w f (origin s) ≠ 0) :
    char a w = 1 :=
  by_contra fun h => hnz (selection hf hinv h)

#print axioms char_flip
#print axioms jet_twist_origin
#print axioms selection_weight
#print axioms selection
end ADM.Quantum.Bargmann
