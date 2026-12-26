import ClockFlow.Robust
import ClockFlow.Dynamics

/-! From measured pair equalities and one simultaneous scalar reading
to the same unitary composition rule for all finite payloads. -/
noncomputable section
namespace ClockFlow
open Complex Envelope
variable {P : Type*} {K : Matrix P P ℂ} {c : ℂ}

theorem Scores.sign_table (s : Scores K c) :
    ∃ S : Matrix P P ℝ, Census.Signs S ∧ K = Matrix.of fun i j => (S i j : ℂ)*c := by
  classical
  let S : Matrix P P ℝ := Matrix.of fun i j => if i=j then 0 else if K i j=c then 1 else -1
  refine ⟨S,⟨?_,?_,?_⟩,?_⟩
  · intro i; simp [S]
  · intro i j
    by_cases ij : i=j
    · simp [S,ij]
    rcases s.split i j ij with h|h
    · simp [S,ij,Ne.symm ij,h,s.asymm h]
    simp [S,ij,Ne.symm ij,h,s.asymm h]
  · intro i j ne
    simp only [S,Matrix.of_apply,if_neg ne]
    split <;> simp
  ext i j
  by_cases ij : i=j
  · simp [S,ij,s.diag]
  rcases s.split i j ij with h|h
  · simp [S,ij,h]
  have a := s.asymm h
  simp only [S,Matrix.of_apply,if_neg ij,if_neg a]
  simp [s.skew i j,h]

variable [Fintype P] {r : P → ℝ} {x : P → ℂ} {b : ℝ}

def Scan (K : Matrix P P ℂ) (b : ℝ) (r : P → ℝ) (x : P → ℂ) : Prop :=
  ∀ i, x i = 1 - act K (fun j => (r j / (b : ℂ))*x j) i

theorem Scan.normalized {S : Matrix P P ℝ} (h : Scan K b r x) (hb : b ≠ 0)
    (eq : K = Matrix.of fun i j => (S i j : ℂ)*(I*b)) : Responds r S x := by
  intro i
  rw [h i,eq,act,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply,smul_eq_mul,ofReal_mul]
  have e : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb
  field_simp

theorem collective_order (s : Scores K (I*b)) (hb : b ≠ 0)
    (q : Budget r) (h : Scan K b r x) {a d e} (f : Floors r a d e)
    (gt : ceiling (angle r Finset.univ) a d e < reading r x) :
    ∃ l, Line K (I*b) l := by
  classical
  obtain ⟨S,t,v⟩ := s.sign_table
  rw [v]
  apply Census.line_of_bulk t s.nonzero
  apply (Census.exact_iff t).mpr
  exact fun i j k p q' g => gt.not_ge
    (triangle_ceiling q t (h.normalized hb v) ⟨i,j,k,p,q',g⟩ f)

variable [DecidableEq P] {A L : Matrix P P ℂ} {u v f g h₀ : ℂ}

theorem scan_order (data : Pairs (solo L) u v f g) {p q : P} (pq : p ≠ q)
    (hfit : mean (solo L p q) (solo L q p) = h₀)
    (bfit : halfGap (solo L p q) (solo L q p) = I*b) (hb : b ≠ 0)
    (s : Budget r) (z : Scan (center (solo L) h₀) b r x) {a d e} (m : Floors r a d e)
    (gt : ceiling (angle r Finset.univ) a d e < reading r x) :
    ∃ l, Line (center (solo L) h₀) (I*b) l := by
  have t := data.dichotomy pq
  dsimp only at t
  rw [hfit,bfit] at t
  exact collective_order (t.resolve_left fun w =>
    mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hb) w.1) hb s z m gt

/-- No reference to the dimension, test gates, or their commutation is
needed in the data. All subsequent choices use a single recovered listing. -/
theorem scan_dynamics (ha : A * L = 1) (hl : L * A = 1) (herm : L.IsHermitian)
    (data : Pairs (solo L) u v f g) {p q : P} (pq : p ≠ q)
    (hfit : mean (solo L p q) (solo L q p) = h₀)
    (bfit : halfGap (solo L p q) (solo L q p) = I*b) (hb : b ≠ 0)
    (s : Budget r) (z : Scan (center (solo L) h₀) b r x) {a d e} (m : Floors r a d e)
    (gt : ceiling (angle r Finset.univ) a d e < reading r x) :
    ∃ l, Line (center (solo L) h₀) (I*b) l ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        (T : P → E →ₗ[ℂ] E) (To : E →ₗ[ℂ] E), (∀ i, (T i).IsSymmetric) → To.IsSymmetric →
        ∃ (U : P → E ≃ₗᵢ[ℂ] E) (V : E ≃ₗᵢ[ℂ] E),
          (∀ i y, U i (face (T i) (L i i - h₀) (-(I*b)) y) = face (T i) (L i i - h₀) (I*b) y) ∧
          (∀ y, V (face To h₀ (-(I*b)) y) = face To h₀ (I*b) y) ∧
          ∀ w, (∃ o X, Occupied A T To h₀ (I*b) w o X) ↔ run (fun i => ⇑(U i)) l (V w) = w := by
  obtain ⟨l,line⟩ := scan_order data pq hfit bfit hb s z m gt
  have f₁ : solo L p q = L p q := by simp [solo,recenter,pq]
  have f₂ : solo L q p = L q p := by simp [solo,recenter,pq.symm]
  have hh : star h₀ = h₀ := by
    rw [← hfit,f₁,f₂]
    exact (real_and_skew herm p q).1
  have hc : star (I*b) = -(I*b) := by simp
  refine ⟨l,line,?_⟩
  intro E _ _ _ T To ht ho
  exact dynamics ha hl line herm hh hc (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hb)) ht ho

end ClockFlow
