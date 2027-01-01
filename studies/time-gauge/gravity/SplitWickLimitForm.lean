import SplitWickLimitConvergence

/-! # Regulator-independent sesquilinear forms on the polynomial domain -/
noncomputable section
namespace ADM.SplitWick.Wave
open Grid MvPolynomial Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 850000
variable {β κ : Type}

abbrev Form (β κ : Type) := Poly β κ →ₗ⋆[ℂ] Poly β κ →ₗ[ℂ] ℂ

theorem monomial_basis {σ : Type} (n : σ →₀ ℕ) (c : ℂ) :
    monomial n c = (c * (Real.sqrt (weight n):ℂ)) • basis n := by
  have h : (Real.sqrt (weight n):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos n)).ne'
  rw [basis,number,smul_smul,mul_assoc,mul_inv_cancel₀ h,mul_one,
    smul_monomial,smul_eq_mul,mul_one]

theorem form_ext {A B : Form β κ}
    (h : ∀ n m, A (basis n) (basis m) = B (basis n) (basis m)) : A = B := by
  apply LinearMap.ext
  intro u
  induction u using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | monomial n c =>
    have he : A (basis n) = B (basis n) := by
      apply LinearMap.ext
      intro v
      induction v using MvPolynomial.induction_on' with
      | add f g hf hg => rw [map_add,map_add,hf,hg]
      | monomial m d => rw [monomial_basis,map_smul,map_smul,h]
    rw [monomial_basis,map_smulₛₗ,map_smulₛₗ,he]

/-- Limit symbols on all finite-dimensional real wave spaces. -/
abbrev ClassicalData (β κ : Type) := ∀ T : Finset β, (Label (↥T) κ → ℝ) → ℂ

/-- The data of real classical values specify the matrix elements
without mentioning any discretization, lattice spacing, or cutoff. -/
def Encodes (s : ℝ) (f : ClassicalData β κ) (B : Form β κ) : Prop :=
  ∀ T : Finset β, ∃ P : MvPolynomial (Label (↥T) κ) ℂ,
    (∀ q, realValue q P = f T q) ∧ ∀ n m : (β × κ) →₀ ℕ,
      Covers T n → Covers T m → B (basis n) (basis m) = extract s T n m P

theorem Encodes.unique {s : ℝ} {f : ClassicalData β κ} {A B : Form β κ}
    (h : Encodes s f A) (g : Encodes s f B) : A = B := by
  classical
  apply form_ext
  intro n m
  obtain ⟨T,hn,hm⟩ := finite_cover n m
  obtain ⟨P,hP,hA⟩ := h T
  obtain ⟨Q,hQ,hB⟩ := g T
  rw [hA n m hn hm,hB n m hn hm,real_ext (p:=P) (q:=Q) (fun x => (hP x).trans (hQ x).symm)]

def Converges (U : ℕ → Op β κ) (B : Form β κ) : Prop :=
  ∀ u v, Tendsto (fun j => gram u (U j v)) atTop (𝓝 (B u v))

theorem form_of_basis (U : ℕ → Op β κ)
    (h : ∀ n m, ∃ z : ℂ, Tendsto (fun j => gram (basis n) (U j (basis m))) atTop (𝓝 z)) :
    ∃ B : Form β κ, Converges U B := by
  have hall (u v : Poly β κ) : ∃ z : ℂ, Tendsto (fun j => gram u (U j v)) atTop (𝓝 z) := by
    induction u using MvPolynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨a,ha⟩ := hf
      obtain ⟨b,hb⟩ := hg
      exact ⟨a+b,by simpa only [gram_add_left] using ha.add hb⟩
    | monomial n c =>
      induction v using MvPolynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨a,ha⟩ := hf
        obtain ⟨b,hb⟩ := hg
        exact ⟨a+b,by simpa only [map_add,gram_add_right] using ha.add hb⟩
      | monomial m d =>
        obtain ⟨z,hz⟩ := h n m
        simp only [monomial_basis,map_smul,gram_smul_left,gram_smul_right]
        exact ⟨_,(hz.const_mul _).const_mul _⟩
  choose z hz using hall
  let row (u : Poly β κ) : Module.Dual ℂ (Poly β κ) := {
    toFun := z u
    map_add' := fun v w => tendsto_nhds_unique (hz u (v+w))
      (by simpa only [map_add,gram_add_right] using (hz u v).add (hz u w))
    map_smul' := fun c v => tendsto_nhds_unique (hz u (c • v))
      (by simpa only [map_smul,gram_smul_right,RingHom.id_apply,smul_eq_mul]
        using (hz u v).const_mul c)
  }
  let B : Form β κ := {
    toFun := row
    map_add' := by
      intro u v
      apply LinearMap.ext
      intro w
      exact tendsto_nhds_unique (hz (u+v) w)
        (by simpa only [gram_add_left] using (hz u w).add (hz v w))
    map_smul' := by
      intro c u
      apply LinearMap.ext
      intro w
      exact tendsto_nhds_unique (hz (c • u) w)
        (by simpa only [gram_smul_left] using (hz u w).const_mul (conj c))
  }
  exact ⟨B,hz⟩

/-- Convergence of the real classical samples on every finite wave space
gives a unique form and convergence on every pair of polynomial vectors. -/
theorem form_limit {α I : ℕ → Type} [∀ j, DecidableEq (α j)]
    [DecidableEq β] [DecidableEq κ] [Finite κ]
    (F : ∀ j, Frame (α j) β) (s : ℝ) (hs : ∀ᶠ j in atTop, (F j).s = s)
    (J : ∀ j, Finset (I j)) (d : ∀ j, I j → ℂ) (l : ∀ j, I j → List (Label (α j) κ))
    (D : ℕ) (hD : ∀ j, ∀ i ∈ J j, (l j i).length ≤ D)
    (hT : ∀ T : Finset β, ∀ᶠ j in atTop, T ⊆ (F j).modes)
    (f : ClassicalData β κ) (hf : ∀ T q,
      Tendsto (fun j => value (J j) (d j) (l j) ((F j).samples T q)) atTop (𝓝 (f T q))) :
    ∃ B : Form β κ, Encodes s f B ∧
      Converges (fun j => (F j).quantum (J j) (d j) (l j)) B := by
  have h (T : Finset β) := matrix_limit F s hs J d l D hD T (hT T) (f T) (hf T)
  obtain ⟨B,hB⟩ := form_of_basis (fun j => (F j).quantum (J j) (d j) (l j)) (by
    intro n m
    obtain ⟨T,hn,hm⟩ := finite_cover n m
    obtain ⟨P,_,_,hp⟩ := h T
    exact ⟨_,hp n m hn hm⟩)
  refine ⟨B,?_,hB⟩
  intro T
  obtain ⟨P,_,hr,hp⟩ := h T
  exact ⟨P,hr,fun n m hn hm => tendsto_nhds_unique (hB _ _) (hp n m hn hm)⟩

#print axioms monomial_basis
#print axioms form_ext
#print axioms Encodes.unique
#print axioms form_of_basis
#print axioms form_limit
end ADM.SplitWick.Wave
