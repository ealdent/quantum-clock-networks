import Frontiers.programmable_measurements.extensions.Menu

/-! Total variation error is convex when both the target and the
program are mixed with the same weights. A single fixed detector thus
handles the whole convex hull of the targets it already handles. -/
namespace ProgMenu
open Matrix ProgMeas Finset
open scoped ComplexOrder Kronecker
noncomputable section

variable {d m D : ℕ} {δ : ℝ}

abbrev Target (d m : ℕ) := Fin m → Mat (Fin d)
abbrev Device (d m D : ℕ) := Fin m → Mat (Fin d × Fin D)

def implements (T : Device d m D) (δ : ℝ) (A : Target d m) : Prop :=
  ∃ σ : Mat (Fin D), IsState σ ∧ ∀ ρ : Mat (Fin d), IsState ρ →
    tvDist (fun j => (T j * (ρ ⊗ₖ σ)).trace.re) (fun j => (A j * ρ).trace.re) ≤ δ

def Covers (S : Set (Target d m)) (D : ℕ) (δ : ℝ) : Prop :=
  ∃ T : Device d m D, IsPOVM T ∧ ∀ A ∈ S, implements T δ A

theorem tv_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p q r s : Fin m → ℝ) :
    tvDist (fun j => a*p j + b*r j) (fun j => a*q j + b*s j) ≤
      a * tvDist p q + b * tvDist r s := by
  have each (j : Fin m) :
      |a*p j + b*r j - (a*q j + b*s j)| ≤ a*|p j-q j| + b*|r j-s j| := by
    rw [show a*p j + b*r j - (a*q j + b*s j) = a*(p j-q j) + b*(r j-s j) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb])
  have h := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  unfold tvDist
  linarith

theorem convex_implements (T : Device d m D) (δ : ℝ) :
    Convex ℝ {A | implements T δ A} := by
  rintro A ⟨σ,s,hs⟩ B ⟨τ,t,ht⟩ a b ha hb hab
  refine ⟨a • σ + b • τ,⟨(s.1.smul ha).add (t.1.smul hb),?_⟩,?_⟩
  · rw [trace_add,trace_smul,trace_smul,s.2,t.2,← add_smul,hab,one_smul]
  intro ρ state
  simp only [Pi.add_apply,Pi.smul_apply, Matrix.kronecker_add, Matrix.kronecker_smul,
    Matrix.mul_add,Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul,
    Complex.add_re, Complex.smul_re, smul_eq_mul]
  refine (tv_mix ha hb _ _ _ _).trans ?_
  apply (add_le_add (mul_le_mul_of_nonneg_left (hs ρ state) ha)
    (mul_le_mul_of_nonneg_left (ht ρ state) hb)).trans
  rw [← add_mul,hab,one_mul]

theorem convexification (S : Set (Target d m)) :
    Covers (convexHull ℝ S) D δ ↔ Covers S D δ := by
  constructor
  · rintro ⟨T,h,g⟩
    exact ⟨T,h,fun A a => g A (subset_convexHull ℝ S a)⟩
  · rintro ⟨T,h,g⟩
    exact ⟨T,h,fun A a => convexHull_min (show S ⊆ {A | implements T δ A} from
      fun {A} hx => g A hx) (convex_implements T δ) a⟩

theorem monotone {S : Set (Target d m)} {ε : ℝ} (h : Covers S D δ)
    (le : δ ≤ ε) : Covers S D ε := by
  obtain ⟨T,v,q⟩ := h
  refine ⟨T,v,fun A hA => ?_⟩
  obtain ⟨σ,s,m⟩ := q A hA
  exact ⟨σ,s,fun ρ st => (m ρ st).trans le⟩

theorem fixed (r : Fin m → ℕ) :
    Covers {A : Target d m | IsProjMeas r A} D δ ↔ IsUniversalProgram d D r δ :=
  Iff.rfl

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Construct the joint detector on a program of size ∑ᵢ Dᵢ. No
classical outcome processing indexed by the requested measurement. -/
theorem combine (S : K → Set (Target d m)) (size : K → ℕ)
    (h : ∀ k, Covers (S k) (size k) δ) : Covers (⋃ k, S k) (∑ k, size k) δ := by
  choose T ht sub using h
  let N := fun k => Fin (size k)
  have card : Fintype.card (Σ k, N k) = ∑ k, size k := by simp [N,Fintype.card_sigma]
  let e : Fin (∑ k, size k) ≃ (Σ k, N k) := (Fintype.equivFinOfCardEq card).symm
  refine ⟨menu (joint (Fin d) e) T,valid _ ht,fun A hA => ?_⟩
  obtain ⟨k,a⟩ := Set.mem_iUnion.mp hA
  obtain ⟨σ,s,q⟩ := sub k A a
  refine ⟨selected e k σ,state _ _ s,fun ρ r => ?_⟩
  simp only [probability]
  exact q ρ r

end
end ProgMenu
