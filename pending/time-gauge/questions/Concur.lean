import Beats
import Jointly
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Instances.Matrix

/- One state of the universe that never comes back is enough for one time. Not all states have to go away. -/
namespace Concur
open Typical Untold Bare Beats Matrix Filter Polynomial
open scoped InnerProductSpace Topology Kronecker

section numbers
variable {n m A B : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing A] [CommRing B]

/-- Zero if the two tables have an eigenvalue in common. -/
def both (X Y : Matrix n n A) : A := (X ⊗ₖ (1 : Matrix n n A) - (1 : Matrix n n A) ⊗ₖ Yᵀ).det

/-- One question after another, up to a factor, written with the products of their "yes" states. -/
def side (G : Matrix n n A) (M : Matrix n m A) (G' : Matrix m m A) (M' : Matrix m n A) : Matrix n n A := G.adjugate * M * G'.adjugate * M'

theorem both_map (f : A →+* B) (X Y : Matrix n n A) : f (both X Y) = both (X.map f) (Y.map f) := by
  unfold both
  rw [RingHom.map_det]
  congr 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [RingHom.mapMatrix_apply, map_apply, sub_apply, kronecker_apply, transpose_apply, map_sub, map_mul, one_apply, apply_ite f, map_one, map_zero]

theorem side_map (f : A →+* B) (G : Matrix n n A) (M : Matrix n m A) (G' : Matrix m m A) (M' : Matrix m n A) : (side G M G' M').map f = side (G.map f) (M.map f) (G'.map f) (M'.map f) := by
  have a : (G.adjugate).map f = (G.map f).adjugate := RingHom.map_adjugate f G
  have a' : (G'.adjugate).map f = (G'.map f).adjugate := RingHom.map_adjugate f G'
  unfold side
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, a, a']

/-- Two tables with a common eigenvalue `μ`. -/
theorem eigen {X Y : Matrix n n ℂ} {μ : ℂ} {u v : n → ℂ} (u0 : u ≠ 0) (v0 : v ≠ 0) (hu : X *ᵥ u = μ • u) (hv : Y *ᵥ v = μ • v) : both X Y = 0 := by
  -- An eigenvalue of `Y` is one of its transpose.
  obtain ⟨z, z0, hz⟩ : ∃ z ≠ 0, Yᵀ *ᵥ z = μ • z := by
    have : (Y - μ • 1).det = 0 := exists_mulVec_eq_zero_iff.mp ⟨v, v0, by rw [sub_mulVec, hv, smul_mulVec, one_mulVec, sub_self]⟩
    rw [← det_transpose] at this
    obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.mpr this
    refine ⟨z, z0, sub_eq_zero.mp ?_⟩
    rwa [transpose_sub, transpose_smul, transpose_one, sub_mulVec, smul_mulVec, one_mulVec] at hz
  have pro : ∀ P Q : Matrix n n ℂ, (P ⊗ₖ Q) *ᵥ (fun p : n × n => u p.1 * z p.2) = fun p => (P *ᵥ u) p.1 * (Q *ᵥ z) p.2 := fun P Q => by
    funext ⟨i, j⟩
    simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine exists_mulVec_eq_zero_iff.mp ⟨fun p => u p.1 * z p.2, fun h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp u0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp z0
    exact mul_ne_zero hi hj (congrFun h (i, j))
  · rw [sub_mulVec, pro, pro, one_mulVec, one_mulVec, hu, hz]
    funext p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring

/-- If `μ` is not an eigenvalue of `X`, then `X` has none in common with `μ` times the unit table. -/
theorem number (X : Matrix n n ℂ) {μ : ℂ} (h : ∀ v, X *ᵥ v = μ • v → v = 0) : both X (μ • 1) ≠ 0 := by
  have e : X ⊗ₖ (1 : Matrix n n ℂ) - (1 : Matrix n n ℂ) ⊗ₖ (μ • (1 : Matrix n n ℂ))ᵀ = (X - μ • 1) ⊗ₖ (1 : Matrix n n ℂ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [sub_apply, kronecker_apply, transpose_apply, smul_apply, smul_eq_mul, one_apply, eq_comm (a := l)]
    ring
  unfold both
  rw [e, det_kronecker, det_one, one_pow, mul_one]
  refine pow_ne_zero _ fun d => ?_
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.mpr d
  rw [sub_mulVec, smul_mulVec, one_mulVec] at hv
  exact v0 (h v (sub_eq_zero.mp hv))

end numbers

section states
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {n m : ℕ} {P P' Q : J →L[ℂ] J} {a a' : Fin n → J} {b : Fin m → J}

/-- The products of the states `a` with the states `b`. -/
def cross (a : Fin n → J) (b : Fin m → J) : Matrix (Fin n) (Fin m) ℂ := of fun i j => ⟪a i, b j⟫_ℂ

/-- `P` is the question with the "yes" states `a`. -/
structure Of (P : J →L[ℂ] J) (a : Fin n → J) : Prop where
  sym : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ
  keep : ∀ i, P (a i) = a i
  mem : ∀ y, ∃ v : Fin n → ℂ, P y = ∑ i, v i • a i

theorem row (a : Fin n → J) (b : Fin m → J) (v : Fin m → ℂ) (i : Fin n) : ⟪a i, ∑ j, v j • b j⟫_ℂ = (cross a b *ᵥ v) i := by
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]; rfl

theorem norm_sq (y : J) : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K y

theorem Of.own (h : Of P a) (v : Fin n → ℂ) : P (∑ i, v i • a i) = ∑ i, v i • a i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h.keep]

theorem Of.twice (h : Of P a) (y : J) : P (P y) = P y := by
  obtain ⟨v, hv⟩ := h.mem y
  rw [hv, h.own]

theorem Of.square (h : Of P a) (y : J) : ⟪P y, y⟫_ℂ = ((‖P y‖ ^ 2 : ℝ) : ℂ) := by
  rw [← norm_sq, h.sym, h.sym, h.twice]

theorem Of.le (h : Of P a) (y : J) : ‖P y‖ ≤ ‖y‖ := by
  have e : ‖P y‖ ^ 2 ≤ ‖P y‖ * ‖y‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (P y) y
    rwa [h.square, Complex.norm_real, norm_pow, norm_norm] at this
  rcases (norm_nonneg (P y)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg _
  · rw [sq] at e; exact le_of_mul_le_mul_left e z

/-- A question that keeps the length of a state keeps the state. -/
theorem Of.stay (h : Of P a) {y : J} (e : ‖P y‖ = ‖y‖) : P y = y := by
  have o : ⟪P y, y - P y⟫_ℂ = 0 := by rw [h.sym, map_sub, h.twice, sub_self, inner_zero_right]
  have := norm_add_sq (𝕜 := ℂ) (P y) (y - P y)
  rw [o, add_sub_cancel, map_zero, mul_zero, add_zero, e] at this
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)))).symm

theorem Of.turn (hP : Of P a) (hQ : Of Q b) : ‖P ∘L Q‖ ≤ ‖Q ∘L P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  have e : ‖(P ∘L Q) z‖ ^ 2 ≤ ‖Q ∘L P‖ * ‖z‖ * ‖(P ∘L Q) z‖ := by
    have s : ⟪z, (Q ∘L P) ((P ∘L Q) z)⟫_ℂ = ((‖(P ∘L Q) z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← norm_sq]
      show ⟪z, Q (P (P (Q z)))⟫_ℂ = ⟪P (Q z), P (Q z)⟫_ℂ
      rw [← hQ.sym, ← hP.sym]
    have := norm_inner_le_norm (𝕜 := ℂ) z ((Q ∘L P) ((P ∘L Q) z))
    rw [s, Complex.norm_real, norm_pow, norm_norm] at this
    exact this.trans ((mul_le_mul_of_nonneg_left ((Q ∘L P).le_opNorm _) (norm_nonneg _)).trans (le_of_eq (by ring)))
  rcases (norm_nonneg ((P ∘L Q) z)).eq_or_lt with y | y
  · rw [← y]; positivity
  · rw [sq] at e; exact le_of_mul_le_mul_right e y

/-- The size of the product does not depend on the order. -/
theorem flip (hP : Of P a) (hQ : Of Q b) : ‖P ∘L Q‖ = ‖Q ∘L P‖ := le_antisymm (hP.turn hQ) (hQ.turn hP)

/-- States with a determinant different from zero are independent. -/
theorem only (d : (cross a a).det ≠ 0) {v : Fin n → ℂ} (h : ∑ i, v i • a i = 0) : v = 0 := funext (Fintype.linearIndependent_iff.mp (independent (c := a) d) v h)

/-- What the question makes of any state, up to a factor. -/
theorem Of.make (h : Of P a) (y : J) : (cross a a).det • P y = ∑ i, ((cross a a).adjugate *ᵥ fun i => ⟪a i, y⟫_ℂ) i • a i := by
  obtain ⟨v, hv⟩ := h.mem y
  have e : (fun i => ⟪a i, y⟫_ℂ) = cross a a *ᵥ v := funext fun i => by
    rw [← row, ← hv, ← h.sym, h.keep]
  rw [e, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, hv, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_smul, smul_eq_mul]

/-- One question after another. -/
abbrev after (a : Fin n → J) (b : Fin m → J) : Matrix (Fin n) (Fin n) ℂ := side (cross a a) (cross a b) (cross b b) (cross b a)

theorem Of.chain (hP : Of P a) (hQ : Of Q b) (v : Fin n → ℂ) : ((cross a a).det * (cross b b).det) • P (Q (∑ i, v i • a i)) = ∑ i, (after a b *ᵥ v) i • a i := by
  have q := hQ.make (∑ i, v i • a i)
  simp only [row] at q
  rw [← smul_smul, ← map_smul P, q, hP.make]
  simp only [row]
  show ∑ i, ((cross a a).adjugate *ᵥ cross a b *ᵥ (cross b b).adjugate *ᵥ cross b a *ᵥ v) i • a i = _
  simp only [mulVec_mulVec, ← Matrix.mul_assoc]; rfl

theorem comb (u v : Fin n → ℂ) (z : ℂ) : ∑ i, (u - z • v) i • a i = ∑ i, u i • a i - z • ∑ i, v i • a i := by
  simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, smul_eq_mul]

/-- **The size of the product is written in the products of the "yes" states.** Up to a factor, its square is an eigenvalue. -/
theorem Of.size (hP : Of P a) (hQ : Of Q b) (n0 : 0 < n) (d : (cross a a).det ≠ 0) : ∃ v ≠ 0, after a b *ᵥ v = ((cross a a).det * (cross b b).det * ((‖P ∘L Q‖ ^ 2 : ℝ) : ℂ)) • v := by
  let K := Submodule.span ℂ (Set.range a)
  haveI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range a)
  haveI : ProperSpace K := FiniteDimensional.proper ℂ K
  have a0 : a ⟨0, n0⟩ ≠ 0 := (independent (c := a) d).ne_zero _
  haveI : Nontrivial K := ⟨⟨⟨a ⟨0, n0⟩, Submodule.subset_span ⟨_, rfl⟩⟩, 0, fun h => a0 (congrArg Subtype.val h)⟩⟩
  have inK : ∀ y, P y ∈ K := fun y => by
    obtain ⟨v, hv⟩ := hP.mem y
    rw [hv]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Among the "yes" states of length one there is one that the other question keeps best.
  obtain ⟨u, hu, mx⟩ := (isCompact_sphere (0 : K) 1).exists_isMaxOn (NormedSpace.sphere_nonempty.mpr zero_le_one) (f := fun u : K => ‖Q u‖) (by fun_prop)
  have u1 : ‖(u : J)‖ = 1 := by simpa using hu
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp u.2
  have Pu : P u = u := by rw [← hv, hP.own]
  set σ := ‖P ∘L Q‖ with hσ
  have top : ‖Q u‖ = σ := by
    refine le_antisymm ?_ ?_
    · have := (Q ∘L P).le_opNorm u
      rwa [ContinuousLinearMap.comp_apply, Pu, u1, mul_one, ← flip hP hQ] at this
    · rw [hσ, flip hP hQ]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      rw [ContinuousLinearMap.comp_apply]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hP.le y) (norm_nonneg _))
      by_cases z : P y = 0
      · rw [z, map_zero, norm_zero, mul_zero]
      · have p : 0 < ‖P y‖ := norm_pos_iff.mpr z
        have := mx (a := ((‖P y‖⁻¹ : ℝ) : ℂ) • ⟨P y, inK y⟩) (by
          rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm]; exact inv_mul_cancel₀ p.ne')
        have this : ‖Q (((‖P y‖⁻¹ : ℝ) : ℂ) • P y)‖ ≤ ‖Q u‖ := this
        rwa [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ p, mul_comm] at this
  have eq : P (Q u) = ((σ ^ 2 : ℝ) : ℂ) • (u : J) := by
    have h₁ : ‖P (Q u)‖ ≤ σ ^ 2 := by
      have := (P ∘L Q).le_opNorm (Q u)
      rwa [ContinuousLinearMap.comp_apply, hQ.twice, top, ← sq] at this
    have h₂ : ⟪P (Q u), ((σ ^ 2 : ℝ) : ℂ) • (u : J)⟫_ℂ = ((σ ^ 2 * σ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, hP.sym, Pu, hQ.square, top, Complex.ofReal_mul]
    have h₃ := norm_sub_sq (𝕜 := ℂ) (P (Q u)) (((σ ^ 2 : ℝ) : ℂ) • (u : J))
    rw [h₂, norm_smul, u1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_one] at h₃
    have h₄ : RCLike.re ((σ ^ 2 * σ ^ 2 : ℝ) : ℂ) = σ ^ 2 * σ ^ 2 := Complex.ofReal_re _
    rw [h₄] at h₃
    have h₅ : ‖P (Q u)‖ ^ 2 ≤ (σ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have : ‖P (Q u) - ((σ ^ 2 : ℝ) : ℂ) • (u : J)‖ ^ 2 = 0 := le_antisymm (by rw [h₃]; linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
  refine ⟨v, ?_, sub_eq_zero.mp (only d ?_)⟩
  · rintro rfl
    rw [← hv] at u1
    simp at u1
  · rw [comb, ← hP.chain hQ, hv, eq, smul_smul, sub_self]

/-- A number made of the products of the "yes" states. If it is not zero, the size of the product is not the same for the two questions `P` and `P'`. -/
def test (a a' : Fin n → J) (b : Fin m → J) : ℂ := both (after a b) (after a' b) * (cross a a).det

/-- If the number is not zero, the two sizes are different. -/
theorem differ (hP : Of P a) (hP' : Of P' a') (hQ : Of Q b) (n0 : 0 < n) (e : cross a' a' = cross a a) (t : test a a' b ≠ 0) : ‖P ∘L Q‖ ≠ ‖P' ∘L Q‖ := fun h => by
  have d : (cross a a).det ≠ 0 := right_ne_zero_of_mul t
  obtain ⟨u, u0, hu⟩ := hP.size hQ n0 d
  obtain ⟨v, v0, hv⟩ := hP'.size hQ n0 (by rwa [e])
  rw [← h, e] at hv
  exact left_ne_zero_of_mul t (eigen u0 v0 hu hv)

/-- On a straight line the products are polynomials. -/
theorem quad (a e : Fin n → J) (b f : Fin m → J) : ∃ S : Matrix (Fin n) (Fin m) ℂ[X], ∀ z : ℝ, S.map (evalRingHom (z : ℂ)) = cross (a + (z : ℂ) • e) (b + (z : ℂ) • f) := by
  refine ⟨of fun i j => C ⟪a i, b j⟫_ℂ + X * C (⟪a i, f j⟫_ℂ + ⟪e i, b j⟫_ℂ) + X ^ 2 * C ⟪e i, f j⟫_ℂ, fun z => ?_⟩
  ext i j
  show eval (z : ℂ) (C ⟪a i, b j⟫_ℂ + X * C (⟪a i, f j⟫_ℂ + ⟪e i, b j⟫_ℂ) + X ^ 2 * C ⟪e i, f j⟫_ℂ) = ⟪a i + (z : ℂ) • e i, b j + (z : ℂ) • f j⟫_ℂ
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring

/-- So the number is a polynomial there too. -/
theorem line (a e a' e' : Fin n → J) (b f : Fin m → J) : ∃ p : ℂ[X], ∀ z : ℝ, p.eval (z : ℂ) = test (a + (z : ℂ) • e) (a' + (z : ℂ) • e') (b + (z : ℂ) • f) := by
  obtain ⟨S₁, h₁⟩ := quad a e a e
  obtain ⟨S₂, h₂⟩ := quad a e b f
  obtain ⟨S₃, h₃⟩ := quad b f b f
  obtain ⟨S₄, h₄⟩ := quad b f a e
  obtain ⟨S₅, h₅⟩ := quad a' e' a' e'
  obtain ⟨S₆, h₆⟩ := quad a' e' b f
  obtain ⟨S₇, h₇⟩ := quad b f a' e'
  refine ⟨both (side S₁ S₂ S₃ S₄) (side S₅ S₆ S₃ S₇) * S₁.det, fun z => ?_⟩
  show evalRingHom (z : ℂ) _ = _
  rw [map_mul, both_map, side_map, side_map, RingHom.map_det, RingHom.mapMatrix_apply, h₁, h₂, h₃, h₄, h₅, h₆, h₇]; rfl

theorem smooth_test {X : Type*} [TopologicalSpace X] {α α' : X → Fin n → J} {β : X → Fin m → J} (h : Continuous α) (h' : Continuous α') (g : Continuous β) : Continuous fun x => test (α x) (α' x) (β x) := by
  have cr : ∀ {n m : ℕ} {α : X → Fin n → J} {β : X → Fin m → J}, Continuous α → Continuous β → Continuous fun x => cross (α x) (β x) := fun ha hb =>
    continuous_matrix fun i j => ((continuous_apply i).comp ha).inner ((continuous_apply j).comp hb)
  have si : ∀ {α : X → Fin n → J}, Continuous α → Continuous fun x => after (α x) (β x) := fun ha =>
    (((cr ha ha).matrix_adjugate.matrix_mul (cr ha g)).matrix_mul (cr g g).matrix_adjugate).matrix_mul (cr g ha)
  refine Continuous.mul (Continuous.matrix_det (continuous_matrix fun p q => ?_)) (cr h h).matrix_det
  exact (((si h).matrix_elem _ _).mul continuous_const).sub (continuous_const.mul ((si h').matrix_elem _ _))

/-- If the number is not zero at one place, it is not zero near every place. -/
theorem wide {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] (α α' : X →L[ℂ] Fin n → J) (β : X →L[ℂ] Fin m → J) {x₀ : X} (t : test (α x₀) (α' x₀) (β x₀) ≠ 0) :
    IsOpen {x | test (α x) (α' x) (β x) ≠ 0} ∧ Dense {x | test (α x) (α' x) (β x) ≠ 0} := by
  refine ⟨isOpen_ne_fun (smooth_test α.continuous α'.continuous β.continuous) continuous_const, fun x => mem_closure_iff_nhds.mpr fun O hO => ?_⟩
  obtain ⟨p, hp⟩ := line (α x) (α (x₀ - x)) (α' x) (α' (x₀ - x)) (β x) (β (x₀ - x))
  have go : ∀ z : ℝ, p.eval (z : ℂ) = test (α (x + (z : ℂ) • (x₀ - x))) (α' (x + (z : ℂ) • (x₀ - x))) (β (x + (z : ℂ) • (x₀ - x))) := fun z => by simp only [hp, map_add, map_smul]
  have p0 : p ≠ 0 := fun h => t (by
    have := go 1
    rwa [Complex.ofReal_one, one_smul, add_sub_cancel, h, eval_zero, eq_comm] at this)
  have co : Continuous fun z : ℝ => x + (z : ℂ) • (x₀ - x) := continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have O' : (fun z : ℝ => x + (z : ℂ) • (x₀ - x)) ⁻¹' O ∈ 𝓝 (0 : ℝ) := co.continuousAt.preimage_mem_nhds (by simpa using hO)
  have fin : {z : ℝ | p.eval (z : ℂ) = 0}.Finite := ((p.roots.toFinset.finite_toSet).preimage (Complex.ofReal_injective.injOn)).subset fun z hz => by
    simpa [p0] using hz
  obtain ⟨z, hz, g⟩ := ((infinite_of_mem_nhds (0 : ℝ) O').diff fin).nonempty
  exact ⟨_, hz, by rw [Set.mem_setOf_eq, ← go]; exact g⟩

end states

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {n m : ℕ}

/-- The states `c`, moved by the symmetry. -/
def place (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (t : ℝ) (c : Fin n → D) : Fin n → J := fun i => V t (ι (c i))

/-- Their products with each other stay the same. -/
theorem same (c : Fin n → D) (s t : ℝ) : cross (place V ι s c) (place V ι s c) = cross (place V ι t c) (place V ι t c) := by
  ext i j
  show ⟪V s (ι (c i)), V s (ι (c j))⟫_ℂ = ⟪V t (ι (c i)), V t (ι (c j))⟫_ℂ
  rw [(V s).inner_map_map, (V t).inner_map_map]

variable (w : World V ι U H ψ)
include w

/-- The question `c` at the reading `t` has these as its "yes" states. -/
theorem of (c : Fin n → D) (t : ℝ) : Of (asked V ι c t) (place V ι t c) where
  sym x y := (asks w c).both t x y
  keep i := by
    show V t ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-t) (V t (ι (c i))))) = V t (ι (c i))
    have k : ι (c i) ∈ LinearMap.range (put ι c).toLinearMap := ⟨⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
    rw [← w.add, neg_add_cancel, w.none, Submodule.starProjection_eq_self_iff.mpr k]
  mem y := by
    obtain ⟨u, hu⟩ := Submodule.starProjection_apply_mem (LinearMap.range (put ι c).toLinearMap) (V (-t) y)
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp u.2
    refine ⟨v, ?_⟩
    show V t ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-t) y)) = ∑ i, v i • V t (ι (c i))
    rw [← hu]
    show V t (ι u) = _
    rw [← hv, map_sum, map_sum]
    simp only [map_smul]

/-- The steps of a state that never comes back are independent. -/
theorem clear {x : D} (hx : Away V ι x) {f : Fin n → ℕ} {g : Fin m → ℕ} (inj : Function.Injective f) (dis : ∀ i j, f i ≠ g j) {v : Fin n → ℂ} {y : Fin m → ℂ} (h : ∑ i, v i • V (f i) (ι x) = ∑ j, y j • V (g j) (ι x)) : v = 0 := by
  have e : ∀ {n : ℕ} (f : Fin n → ℕ) (v : Fin n → ℂ), Beats.sum V ι 1 x (∑ i, C (v i) * X ^ f i) = ∑ i, v i • V (f i) (ι x) := fun f v => by
    unfold Beats.sum
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, aeval_X, aeval_C, Module.End.mul_apply, power w, mul_one]; rfl
  have z := free w hx one_ne_zero (p := ∑ i, C (v i) * X ^ f i - ∑ j, C (y j) * X ^ g j) (by
    have a := e f v
    have b := e g y
    unfold Beats.sum at a b ⊢
    rw [map_sub, LinearMap.sub_apply, a, b, h, sub_self])
  funext i
  have := congrArg (fun p => p.coeff (f i)) z
  simp only [coeff_sub, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single i (fun k _ h => by rw [if_neg fun q => h (inj q.symm), mul_zero]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one,
    Finset.sum_eq_zero fun j _ => by rw [if_neg (dis i j), mul_zero], sub_zero] at this
  exact this

/-- The even steps of the state are the "yes" states of both questions. After an odd step the one question has no state in common with the other. -/
theorem steps {x : D} (hx : Away V ι x) (le : n ≤ m) :
    test (place V ι 1 fun i : Fin n => U ((2 * i : ℕ) : ℝ) x) (place V ι 0 fun i : Fin n => U ((2 * i : ℕ) : ℝ) x) (place V ι 0 fun j : Fin m => U ((2 * j : ℕ) : ℝ) x) ≠ 0 := by
  let c : Fin n → D := fun i => U ((2 * i : ℕ) : ℝ) x
  let c' : Fin m → D := fun j => U ((2 * j : ℕ) : ℝ) x
  have ea : ∀ i, place V ι 1 c i = V ((2 * i + 1 : ℕ) : ℝ) (ι x) := fun i => by
    show V 1 (ι (U _ x)) = _
    rw [w.stays, ← w.add]; congr 1; push_cast; ring_nf
  have eb : ∀ j, place V ι 0 c' j = V ((2 * j : ℕ) : ℝ) (ι x) := fun j => by
    show V 0 (ι (U _ x)) = _
    rw [w.none, w.stays]
  have hP := of w c 1
  have hP' := of w c 0
  have hQ := of w c' 0
  have det : ∀ {n : ℕ} (a : Fin n → J), (∀ v : Fin n → ℂ, ∑ i, v i • a i = 0 → v = 0) → (cross a a).det ≠ 0 := fun a h =>
    Boundless.gram_ne (Fintype.linearIndependent_iff.mpr fun v hv => congrFun (h v hv))
  have da : (cross (place V ι 1 c) (place V ι 1 c)).det ≠ 0 := det _ fun v hv => by
    simp only [ea] at hv
    exact clear w hx (m := 0) (g := Fin.elim0) (y := 0) (f := fun i : Fin n => 2 * (i : ℕ) + 1) (fun i j h => Fin.ext (by simpa using h)) (fun _ j => j.elim0) (by simpa using hv)
  have db : (cross (place V ι 0 c') (place V ι 0 c')).det ≠ 0 := det _ fun v hv => by
    simp only [eb] at hv
    exact clear w hx (m := 0) (g := Fin.elim0) (y := 0) (f := fun i : Fin m => 2 * (i : ℕ)) (fun i j h => Fin.ext (by simpa using h)) (fun _ j => j.elim0) (by simpa using hv)
  have da' : (cross (place V ι 0 c) (place V ι 0 c)).det ≠ 0 := by rwa [same c 0 1]
  set δ := (cross (place V ι 1 c) (place V ι 1 c)).det * (cross (place V ι 0 c') (place V ι 0 c')).det with hδ
  have δ0 : δ ≠ 0 := mul_ne_zero da db
  -- Before the step the second question keeps all states of the first.
  have one : after (place V ι 0 c) (place V ι 0 c') = δ • 1 := by
    refine Matrix.ext_of_mulVec_single fun k => sub_eq_zero.mp ?_
    generalize (Pi.single k 1 : Fin n → ℂ) = v
    rw [smul_mulVec, one_mulVec]
    refine only da' ?_
    have k : asked V ι c' 0 (∑ i, v i • place V ι 0 c i) = ∑ i, v i • place V ι 0 c i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg _ (hQ.keep (Fin.castLE le i))
    rw [comb, ← hP'.chain hQ, k, hP'.own, same c 0 1, sub_self]
  refine mul_ne_zero ?_ da
  show both (after (place V ι 1 c) (place V ι 0 c')) (after (place V ι 0 c) (place V ι 0 c')) ≠ 0
  rw [one]
  refine number _ fun v hv => ?_
  let u := ∑ i, v i • place V ι 1 c i
  have f : asked V ι c 1 (asked V ι c' 0 u) = u := by
    have := hP.chain hQ v
    rw [← hδ, hv] at this
    refine smul_right_injective J δ0 (this.trans ?_)
    show _ = δ • ∑ i, v i • place V ι 1 c i
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_smul, smul_eq_mul]
  have q : asked V ι c' 0 u = u := hQ.stay (le_antisymm (hQ.le u) (by have := hP.le (asked V ι c' 0 u); rwa [f] at this))
  obtain ⟨y, hy⟩ := hQ.mem u
  rw [q] at hy
  have hy : ∑ i, v i • place V ι 1 c i = ∑ j, y j • place V ι 0 c' j := hy
  simp only [ea, eb] at hy
  exact clear w hx (f := fun i : Fin n => 2 * (i : ℕ) + 1) (g := fun j : Fin m => 2 * (j : ℕ)) (fun i j h => Fin.ext (by simpa using h)) (fun i j => by dsimp only; omega) hy

/-- Let two questions depend on a place `q`, and let every pair of questions occur. If the first question is not the larger one, then near every place there is one at which the size of the product of the two is different at the readings `1` and `0`. -/
theorem near {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] {x : D} (hx : Away V ι x) (n0 : 0 < n) (le : n ≤ m) (F : X →L[ℂ] Fin n → D) (F' : X →L[ℂ] Fin m → D)
    (onto : ∀ c c', ∃ q, F q = c ∧ F' q = c') : ∃ O : Set X, IsOpen O ∧ Dense O ∧ ∀ q ∈ O, ‖asked V ι (F q) 1 ∘L asked V ι (F' q) 0‖ ≠ ‖asked V ι (F q) 0 ∘L asked V ι (F' q) 0‖ := by
  let at_ : ∀ {n : ℕ}, ℝ → (X →L[ℂ] Fin n → D) → X →L[ℂ] Fin n → J := fun t F => ContinuousLinearMap.pi fun i => (V t).toContinuousLinearMap ∘L ι.toContinuousLinearMap ∘L ContinuousLinearMap.proj i ∘L F
  obtain ⟨q, h, h'⟩ := onto (fun i => U ((2 * i : ℕ) : ℝ) x) fun j => U ((2 * j : ℕ) : ℝ) x
  have t := steps w hx le
  rw [← h, ← h'] at t
  obtain ⟨op, de⟩ := wide (at_ 1 F) (at_ 0 F) (at_ 0 F') t
  exact ⟨_, op, de, fun q hq => differ (of w (F q) 1) (of w (F q) 0) (of w (F' q) 0) n0 (same _ _ _) hq⟩

/-- The same for two questions of any size, at some reading. -/
theorem either {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] {x : D} (hx : Away V ι x) (n0 : 0 < n) (m0 : 0 < m) (F : X →L[ℂ] Fin n → D) (F' : X →L[ℂ] Fin m → D)
    (onto : ∀ c c', ∃ q, F q = c ∧ F' q = c') : ∃ O : Set X, IsOpen O ∧ Dense O ∧ ∀ q ∈ O, ∃ t, ‖asked V ι (F q) t ∘L asked V ι (F' q) 0‖ ≠ ‖asked V ι (F q) 0 ∘L asked V ι (F' q) 0‖ := by
  rcases le_total n m with le | le
  · obtain ⟨O, op, de, h⟩ := near w hx n0 le F F' onto
    exact ⟨O, op, de, fun q hq => ⟨1, h q hq⟩⟩
  · obtain ⟨O, op, de, h⟩ := near w hx m0 le F' F fun c c' => (onto c' c).imp fun _ h => h.symm
    refine ⟨O, op, de, fun q hq => ⟨0 - 1, ?_⟩⟩
    have := h q hq
    rwa [flip (of w (F' q) 1) (of w (F q) 0), flip (of w (F' q) 0) (of w (F q) 0), Common.mixed w (F q) (F' q) 0 1] at this

/-- A question that tells time does not come back. -/
theorem back {c : Fin n → D} (h : Tells V ι ψ c) : Far V ι c := by
  obtain ⟨⟨κ, f⟩, -⟩ := h.2.1 ℝ id Function.bijective_id
  exact (Criterion.exactly w c Function.bijective_id).mp ⟨κ, id, f⟩

/-- **One time from one state.** Take any universe with an energy operator, in any state that never changes, and let one state of the universe never come back. Then near any two questions, with `k + 2` and `m + 2` "yes" states, there are two
    questions that each tell time and law, and that share one time. -/
theorem pairs (dense : DenseRange ι) (state : Decided.State ψ) {x : D} (hx : Away V ι x) (k m : ℕ) :
    Dense {p : (Fin (k + 2) → D) × (Fin (m + 2) → D) | Tells V ι ψ p.1 ∧ Tells V ι ψ p.2 ∧ Jointly.OneTime V ι p.1 p.2} := by
  have tell := (Beats.exactly w dense state).mp ⟨x, hx⟩
  obtain ⟨O, op, de, h⟩ := either w hx (Nat.succ_pos (k + 1)) (Nat.succ_pos (m + 1)) (ContinuousLinearMap.fst ℂ (Fin (k + 2) → D) (Fin (m + 2) → D)) (ContinuousLinearMap.snd ℂ _ _) fun c c' => ⟨(c, c'), rfl, rfl⟩
  exact (((tell k).prod (tell m)).inter_of_isOpen_right de op).mono fun p hp => ⟨hp.1.1, hp.1.2, (Jointly.exactly w (back w hp.1.1) (back w hp.1.2)).mpr (h p hp.2)⟩

/-- **One time for many questions.** Under the same conditions take finitely many questions, each with two or more "yes" states. Near them there are questions that each tell time and law, and of which any two share one time. -/
theorem many (dense : DenseRange ι) (state : Decided.State ψ) {x : D} (hx : Away V ι x) {S : Type*} [Fintype S] (k : S → ℕ) :
    Dense {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells V ι ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime V ι (q s) (q s')} := by
  classical
  have tell := (Beats.exactly w dense state).mp ⟨x, hx⟩
  have two : ∀ p : S × S, ∃ O : Set (∀ s, Fin (k s + 2) → D), IsOpen O ∧ Dense O ∧ ∀ q ∈ O, p.1 ≠ p.2 → ∃ t, ‖asked V ι (q p.1) t ∘L asked V ι (q p.2) 0‖ ≠ ‖asked V ι (q p.1) 0 ∘L asked V ι (q p.2) 0‖ := fun p => by
    by_cases ne : p.1 = p.2
    · exact ⟨Set.univ, isOpen_univ, dense_univ, fun _ _ h => absurd ne h⟩
    · obtain ⟨O, op, de, h⟩ := either w hx (Nat.succ_pos (k p.1 + 1)) (Nat.succ_pos (k p.2 + 1)) (ContinuousLinearMap.proj (R := ℂ) (φ := fun s => Fin (k s + 2) → D) p.1) (ContinuousLinearMap.proj p.2) fun (c : Fin (k p.1 + 2) → D) (c' : Fin (k p.2 + 2) → D) => by
        let z : ∀ s, Fin (k s + 2) → D := fun _ _ => 0
        refine ⟨Function.update (Function.update z p.2 c') p.1 c, Function.update_self (β := fun s => Fin (k s + 2) → D) p.1 c _, ?_⟩
        show Function.update (Function.update z p.2 c') p.1 c p.2 = c'
        rw [Function.update_of_ne (Ne.symm ne), Function.update_self]
      exact ⟨O, op, de, fun q hq _ => h q hq⟩
  choose O op de h using two
  have all : ∀ A : Finset (S × S), IsOpen (⋂ p ∈ A, O p) ∧ Dense (⋂ p ∈ A, O p) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert p A _ i =>
      rw [Finset.set_biInter_insert]
      exact ⟨(op p).inter i.1, (de p).inter_of_isOpen_left i.2 (op p)⟩
  have each : Dense (Set.pi Set.univ fun s => {c : Fin (k s + 2) → D | Tells V ι ψ c}) := dense_pi _ fun s _ => tell (k s)
  refine (each.inter_of_isOpen_right (all Finset.univ).2 (all Finset.univ).1).mono fun q hq => ?_
  have t : ∀ s, Tells V ι ψ (q s) := fun s => hq.1 s (Set.mem_univ s)
  exact ⟨t, fun s s' ne => (Jointly.exactly w (back w (t s)) (back w (t s'))).mpr (h (s, s') q (Set.mem_iInter₂.mp hq.2 _ (Finset.mem_univ _)) ne)⟩

#print axioms Of.size
#print axioms steps
#print axioms either
#print axioms pairs
#print axioms many
end Concur
