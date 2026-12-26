import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Rule

/- Two parts with bases m and n, of any finite sizes. X is a Hermitian
   operator of the pair. The readings are related by exp(-i t X). This
   file shows that the parts interact exactly when the readings can be put
   in order. -/
namespace Emerge
open Matrix NormedSpace Topology Filter Set
open scoped Kronecker Matrix.Norms.Operator

/-! ## A number that is zero exactly for a product -/
section Joint
variable {p r : Type*} [Fintype p] [Fintype r]

/-- One two-by-two minor. -/
def minor (R : Matrix p r ℂ) (i j : p) (k l : r) : ℂ := R i k * R j l - R i l * R j k

/-- Sum of the squared sizes of all minors. It is zero when R has rank
    one at most. -/
noncomputable def joint (R : Matrix p r ℂ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, Complex.normSq (minor R i j k l)

theorem joint_nonneg (R : Matrix p r ℂ) : 0 ≤ joint R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem joint_eq_zero (R : Matrix p r ℂ) : joint R = 0 ↔ ∀ i j k l, minor R i j k l = 0 := by
  constructor
  · intro h i j k l
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).mp h i
        (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).mp h1 j (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _).mp h2 k (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => Complex.normSq_nonneg _).mp h3 l
        (Finset.mem_univ _))
  · intro h
    simp [joint, h]

/-- The same number written with traces of R Rᴴ. -/
theorem joint_trace (R : Matrix p r ℂ) :
    (joint R : ℂ) = 2 * trace (R * Rᴴ) ^ 2 - 2 * trace (R * Rᴴ * (R * Rᴴ)) := by
  set g : p → p → ℂ := fun i j => ∑ k, R i k * star (R j k) with hg
  have key : ∀ i j, (∑ k, ∑ l, (Complex.normSq (minor R i j k l) : ℂ)) =
      2 * (g i i * g j j) - 2 * (g i j * g j i) := by
    intro i j
    have e1 : g i i * g j j = ∑ k, ∑ l, R i k * star (R i k) * (R j l * star (R j l)) :=
      Finset.sum_mul_sum _ _ _ _
    have e2 : g j j * g i i = ∑ k, ∑ l, R j k * star (R j k) * (R i l * star (R i l)) :=
      Finset.sum_mul_sum _ _ _ _
    have e3 : g i j * g j i = ∑ k, ∑ l, R i k * star (R j k) * (R j l * star (R i l)) :=
      Finset.sum_mul_sum _ _ _ _
    have e4 : g j i * g i j = ∑ k, ∑ l, R j k * star (R i k) * (R i l * star (R j l)) :=
      Finset.sum_mul_sum _ _ _ _
    have : 2 * (g i i * g j j) - 2 * (g i j * g j i) =
        (g i i * g j j + g j j * g i i) - (g i j * g j i + g j i * g i j) := by ring
    rw [this, e1, e2, e3, e4]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.mul_conj, minor]
    simp only [map_sub, map_mul, Complex.star_def]
    ring
  have t1 : trace (R * Rᴴ) = ∑ i, g i i := rfl
  have t2 : trace (R * Rᴴ * (R * Rᴴ)) = ∑ i, ∑ j, g i j * g j i := rfl
  rw [t1, t2, sq, Finset.sum_mul_sum]
  simp only [joint, Complex.ofReal_sum, key, Finset.mul_sum, Finset.sum_sub_distrib]

/-- **Frames on the two sides do not change it.** -/
theorem joint_local [DecidableEq p] [DecidableEq r] (a : Matrix p p ℂ) (b : Matrix r r ℂ)
    (R : Matrix p r ℂ) (ha : aᴴ * a = 1) (hb : b * bᴴ = 1) : joint (a * R * b) = joint R := by
  have red : a * R * b * (a * R * b)ᴴ = a * (R * Rᴴ) * aᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul]
    calc a * R * b * (bᴴ * (Rᴴ * aᴴ)) = a * R * (b * bᴴ) * Rᴴ * aᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h : (joint (a * R * b) : ℂ) = joint R := by
    rw [joint_trace, joint_trace, red]
    have w : trace (a * (R * Rᴴ) * aᴴ) = trace (R * Rᴴ) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ha, Matrix.one_mul]
    have q : trace (a * (R * Rᴴ) * aᴴ * (a * (R * Rᴴ) * aᴴ)) = trace (R * Rᴴ * (R * Rᴴ)) := by
      calc _ = trace (a * (R * Rᴴ * (aᴴ * a) * (R * Rᴴ)) * aᴴ) := by simp only [Matrix.mul_assoc]
        _ = trace (a * (R * Rᴴ * (R * Rᴴ)) * aᴴ) := by rw [ha, Matrix.mul_one]
        _ = _ := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ha, Matrix.one_mul]
    rw [w, q]
  exact_mod_cast h

/-- Nor do renamings of the rows and columns, or complex conjugation. -/
theorem joint_star (e : p ≃ p) (f : r ≃ r) (R : Matrix p r ℂ) :
    joint (Matrix.of fun i k => star (R (e i) (f k))) = joint R := by
  have h : ∀ i j k l, Complex.normSq (minor (Matrix.of fun i k => star (R (e i) (f k))) i j k l) =
      Complex.normSq (minor R (e i) (e j) (f k) (f l)) := by
    intro i j k l
    rw [← Complex.normSq_conj (minor R (e i) (e j) (f k) (f l))]
    simp [minor]
  simp only [joint, h]
  rw [Equiv.sum_comp e fun i => ∑ j, ∑ k, ∑ l, Complex.normSq (minor R i (e j) (f k) (f l))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.sum_comp e fun j => ∑ k, ∑ l, Complex.normSq (minor R i j (f k) (f l))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.sum_comp f fun k => ∑ l, Complex.normSq (minor R i j k (f l))]
  exact Finset.sum_congr rfl fun k _ => Equiv.sum_comp f fun l => Complex.normSq (minor R i j k l)
end Joint

/-! ## A number that grows from zero -/

/-- **An analytic quantity that starts at its least value either stays
    there or increases strictly for a while.** -/
theorem climbs (g : ℝ → ℝ) (an : ∀ t, AnalyticAt ℝ g t) (zero : g 0 = 0) (pos : ∀ t, 0 ≤ g t)
    (moves : ¬ ∀ᶠ t in 𝓝 0, g t = 0) : ∃ T > 0, StrictMonoOn g (Icc 0 T) := by
  have diff : Differentiable ℝ g := fun t => (an t).differentiableAt
  have dan : AnalyticAt ℝ (deriv g) 0 := (an 0).deriv
  have dcont : Continuous (deriv g) :=
    continuous_iff_continuousAt.mpr fun t => (an t).deriv.continuousAt
  rcases dan.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    apply moves
    obtain ⟨e, he, ball⟩ := Metric.eventually_nhds_iff_ball.mp h
    refine Metric.eventually_nhds_iff_ball.mpr ⟨e, he, fun t ht => ?_⟩
    have := (convex_ball (0 : ℝ) e).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := g)
      diff.differentiableOn (fun x hx => ?_) ht (Metric.mem_ball_self he)
    · rw [this, zero]
    · rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
      ext
      simpa using ball x hx
  · obtain ⟨e, he, ball⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp h)
    have ne : ∀ x ∈ Ioo 0 e, deriv g x ≠ 0 := fun x hx =>
      ball x (by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2) (by simpa using hx.1.ne')
    have up : ∀ x ∈ Ioo 0 e, 0 < deriv g x := by
      by_contra bad
      push_neg at bad
      obtain ⟨x, hx, neg⟩ := bad
      have down : ∀ y ∈ Ioo 0 e, deriv g y < 0 := by
        intro y hy
        by_contra q
        push_neg at q
        have img := isPreconnected_Ioo.intermediate_value hx hy dcont.continuousOn
        obtain ⟨z, hz, ez⟩ := img ⟨neg, q⟩
        exact ne z hz ez
      have anti : StrictAntiOn g (Icc 0 (e/2)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _) diff.continuous.continuousOn fun y hy => by
          rw [interior_Icc] at hy
          exact down y ⟨hy.1, by linarith [hy.2]⟩
      have := anti (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
      rw [zero] at this
      exact absurd (pos (e/2)) (not_le.mpr this)
    exact ⟨e/2, by linarith,
      strictMonoOn_of_deriv_pos (convex_Icc _ _) diff.continuous.continuousOn fun y hy => by
        rw [interior_Icc] at hy
        exact up y ⟨hy.1, by linarith [hy.2]⟩⟩

/-! ## The readings and the frames on the parts -/
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

section Turn
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The relation between two readings a separation t apart. -/
noncomputable def turn (X : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  exp ℝ (t • ((-Complex.I) • X))

theorem turn_zero (X : Matrix ι ι ℂ) : turn X 0 = 1 := by simp [turn]

theorem turn_add (X : Matrix ι ι ℂ) (s t : ℝ) : turn X (s + t) = turn X s * turn X t := by
  unfold turn
  rw [add_smul]
  exact exp_add_of_commute ((Commute.refl _).smul_left s |>.smul_right t)

theorem turn_star {X : Matrix ι ι ℂ} (h : X.IsHermitian) (t : ℝ) :
    (turn X t)ᴴ = turn X (-t) := by
  unfold turn
  rw [← star_eq_conjTranspose, star_exp]
  congr 1
  rw [star_smul, star_smul, star_eq_conjTranspose X, h.eq]
  simp

theorem turn_unitary {X : Matrix ι ι ℂ} (h : X.IsHermitian) (t : ℝ) :
    turn X t ∈ unitaryGroup ι ℂ := mem_unitaryGroup_iff.mpr (by
  rw [star_eq_conjTranspose, turn_star h, ← turn_add, add_neg_cancel, turn_zero])

/-- Reading off one entry. -/
noncomputable def entry (x y : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ x y)

theorem entry_deriv (X : Matrix ι ι ℂ) (x y : ι) :
    HasDerivAt (fun t : ℝ => turn X t x y) ((-Complex.I) * X x y) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • X) (0 : ℝ)
  rw [zero_smul, exp_zero, one_mul] at h
  exact (entry x y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

theorem entry_analytic (X : Matrix ι ι ℂ) (x y : ι) (t : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => turn X t x y) t := by
  have h1 : AnalyticAt ℝ (fun t : ℝ => t • ((-Complex.I) • X)) t :=
    analyticAt_id.smul analyticAt_const
  have h2 : AnalyticAt ℝ (fun t : ℝ => exp ℝ (t • ((-Complex.I) • X))) t :=
    AnalyticAt.comp (exp_analytic _) h1
  exact ((entry x y).analyticAt _).comp h2
end Turn

/-- The relation between readings as a unitary. -/
noncomputable def law {X : Matrix (m × n) (m × n) ℂ} (h : X.IsHermitian) (t : ℝ) :
    unitaryGroup (m × n) ℂ :=
  ⟨turn X t, turn_unitary h t⟩

theorem law_block {X : Matrix (m × n) (m × n) ℂ} (h : X.IsHermitian) (s t : ℝ) :
    law h s * (law h t)⁻¹ = law h (s - t) := by
  apply Subtype.ext
  show turn X s * star (turn X t) = turn X (s - t)
  rw [star_eq_conjTranspose, turn_star h, ← turn_add, sub_eq_add_neg]

/-- Frames that act on each part separately. -/
def locals (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Subgroup (unitaryGroup (m × n) ℂ) where
  carrier := {u | ∃ a ∈ unitaryGroup m ℂ, ∃ b ∈ unitaryGroup n ℂ,
    (u : Matrix (m × n) (m × n) ℂ) = a ⊗ₖ b}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := by
    rintro u v ⟨a, ha, b, hb, hu⟩ ⟨c, hc, d, hd, hv⟩
    exact ⟨a * c, mul_mem ha hc, b * d, mul_mem hb hd, by
      rw [Submonoid.coe_mul, hu, hv, Matrix.mul_kronecker_mul]⟩
  inv_mem' := by
    rintro u ⟨a, ha, b, hb, hu⟩
    refine ⟨star a, unitary.star_mem ha, star b, unitary.star_mem hb, ?_⟩
    show star (u : Matrix (m × n) (m × n) ℂ) = _
    rw [hu, star_eq_conjTranspose, conjTranspose_kronecker]
    rfl

/-- An operator of the pair, with rows for the first part and columns for
    the second. A product operator becomes a matrix of rank one. -/
def realign (U : Matrix (m × n) (m × n) ℂ) : Matrix (m × m) (n × n) ℂ :=
  Matrix.of fun p q => U (p.1, q.1) (p.2, q.2)

/-- How far an operator is from acting on the parts separately. -/
noncomputable def content (U : Matrix (m × n) (m × n) ℂ) : ℝ := joint (realign U)

omit [DecidableEq m] [DecidableEq n] in
private theorem shuffle (F : m → n → m → n → ℂ) :
    ∑ p', ∑ q', ∑ p, ∑ q, F p' q' p q = ∑ q, ∑ q', ∑ p, ∑ p', F p' q' p q := by
  calc ∑ p', ∑ q', ∑ p, ∑ q, F p' q' p q
      = ∑ q', ∑ p', ∑ p, ∑ q, F p' q' p q := Finset.sum_comm
    _ = ∑ q', ∑ p, ∑ p', ∑ q, F p' q' p q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q', ∑ p, ∑ q, ∑ p', F p' q' p q :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q', ∑ q, ∑ p, ∑ p', F p' q' p q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [DecidableEq m] [DecidableEq n] in
theorem realign_local (a c : Matrix m m ℂ) (b d : Matrix n n ℂ) (U : Matrix (m × n) (m × n) ℂ) :
    realign ((a ⊗ₖ b) * U * (c ⊗ₖ d)) = (a ⊗ₖ cᵀ) * realign U * (bᵀ ⊗ₖ d) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [realign, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.transpose_apply, Finset.sum_mul]
  rw [shuffle fun p' q' p q => a i p * b j q * U (p, q) (p', q') * (c p' i' * d q' j')]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Frames on the parts do not change the content of a block.** -/
theorem content_local {a b : unitaryGroup (m × n) ℂ} (ha : a ∈ locals m n) (hb : b ∈ locals m n)
    (U : Matrix (m × n) (m × n) ℂ) :
    content ((a : Matrix (m × n) (m × n) ℂ) * U * (b : Matrix (m × n) (m × n) ℂ)) = content U := by
  obtain ⟨a1, h1, a2, h2, ea⟩ := ha
  obtain ⟨b1, k1, b2, k2, eb⟩ := hb
  unfold content
  rw [ea, eb, realign_local]
  apply joint_local
  · rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have e1 : a1ᴴ * a1 = 1 := mem_unitaryGroup_iff'.mp h1
    have e2 : b1ᵀᴴ * b1ᵀ = 1 := by
      have : b1 * b1ᴴ = 1 := mem_unitaryGroup_iff.mp k1
      show b1ᴴᵀ * b1ᵀ = 1
      rw [← transpose_mul, this, transpose_one]
    rw [e1, e2, one_kronecker_one]
  · rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have e1 : a2ᵀ * a2ᵀᴴ = 1 := by
      have : a2ᴴ * a2 = 1 := mem_unitaryGroup_iff'.mp h2
      show a2ᵀ * a2ᴴᵀ = 1
      rw [← transpose_mul, this, transpose_one]
    have e2 : b2 * b2ᴴ = 1 := mem_unitaryGroup_iff.mp k2
    rw [e1, e2, one_kronecker_one]

omit [DecidableEq m] [DecidableEq n] in
/-- An operator and its adjoint have the same content. -/
theorem content_star (U : Matrix (m × n) (m × n) ℂ) : content Uᴴ = content U := by
  have : realign Uᴴ = Matrix.of fun i k =>
      star (realign U ((Equiv.prodComm m m) i) ((Equiv.prodComm n n) k)) := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    simp [realign, conjTranspose_apply]
  unfold content
  rw [this]
  exact joint_star _ _ _

/-- The operator is a sum of one term for each part. -/
def NoInteraction (X : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (a : Matrix m m ℂ) (b : Matrix n n ℂ), X = a ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ b

theorem normSq_analytic {f : ℝ → ℂ} {t : ℝ} (h : AnalyticAt ℝ f t) :
    AnalyticAt ℝ (fun t => Complex.normSq (f t)) t := by
  have re : AnalyticAt ℝ (fun t => (f t).re) t := (Complex.reCLM.analyticAt _).comp h
  have im : AnalyticAt ℝ (fun t => (f t).im) t := (Complex.imCLM.analyticAt _).comp h
  simpa only [Complex.normSq_apply] using (re.mul re).add (im.mul im)

theorem joint_analytic {p r : Type*} [Fintype p] [Fintype r] (R : ℝ → Matrix p r ℂ) (t : ℝ)
    (h : ∀ i k, AnalyticAt ℝ (fun t => R t i k) t) : AnalyticAt ℝ (fun t => joint (R t)) t := by
  unfold joint
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun l _ => ?_
  exact normSq_analytic (((h i k).mul (h j l)).sub ((h i l).mul (h j k)))

omit [Fintype m] [Fintype n] in
/-- The two terms can be read off slices of the operator. -/
theorem slices (X : Matrix (m × n) (m × n) ℂ) (o : m) (u : n)
    (key : ∀ i i' j j', X (i, j) (i', j') =
      X (i, u) (i', u) * (1 : Matrix n n ℂ) j j' + (1 : Matrix m m ℂ) i i' * X (o, j) (o, j')
        - (1 : Matrix m m ℂ) i i' * (1 : Matrix n n ℂ) j j' * X (o, u) (o, u)) :
    X = (Matrix.of fun i i' => X (i, u) (i', u)) ⊗ₖ (1 : Matrix n n ℂ) +
      (1 : Matrix m m ℂ) ⊗ₖ (Matrix.of (fun j j' => X (o, j) (o, j')) - X (o, u) (o, u) • 1) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [key i i' j j']
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- If every block over a short range is a product, the parts do not
    interact. -/
theorem quiet (X : Matrix (m × n) (m × n) ℂ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), content (turn X t) = 0) : NoInteraction X := by
  rcases isEmpty_or_nonempty m with em | ⟨⟨o⟩⟩
  · exact ⟨0, 0, by ext ⟨i, _⟩; exact em.elim i⟩
  rcases isEmpty_or_nonempty n with en | ⟨⟨u⟩⟩
  · exact ⟨0, 0, by ext ⟨_, j⟩; exact en.elim j⟩
  -- the derivative at zero of the minor with rows (i,i'), (o,o) and columns (j,j'), (u,u)
  refine ⟨_, _, slices X o u fun i i' j j' => ?_⟩
  have zero : ∀ᶠ t in 𝓝 (0 : ℝ), turn X t (i, j) (i', j') * turn X t (o, u) (o, u) -
      turn X t (i, u) (i', u) * turn X t (o, j) (o, j') = 0 := by
    filter_upwards [h] with t ht
    exact (joint_eq_zero _).mp ht (i, i') (o, o) (j, j') (u, u)
  have d := ((entry_deriv X (i, j) (i', j')).mul (entry_deriv X (o, u) (o, u))).sub
    ((entry_deriv X (i, u) (i', u)).mul (entry_deriv X (o, j) (o, j')))
  have z : HasDerivAt (fun t : ℝ => turn X t (i, j) (i', j') * turn X t (o, u) (o, u) -
      turn X t (i, u) (i', u) * turn X t (o, j) (o, j')) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq zero
  have e := d.unique z
  have kr : ∀ (i i' : m) (j j' : n), (1 : Matrix (m × n) (m × n) ℂ) (i, j) (i', j') =
      (1 : Matrix m m ℂ) i i' * (1 : Matrix n n ℂ) j j' := by
    intro i i' j j'
    rw [← one_kronecker_one]; rfl
  simp only [turn_zero, kr, Matrix.one_apply_eq] at e
  linear_combination Complex.I * e + (X (i, j) (i', j') - (X (i, u) (i', u) *
    (1 : Matrix n n ℂ) j j' + (1 : Matrix m m ℂ) i i' * X (o, j) (o, j') -
    (1 : Matrix m m ℂ) i i' * (1 : Matrix n n ℂ) j j' * X (o, u) (o, u))) * Complex.I_sq

/-- An operator of the first part, as an operator of the pair. -/
def left (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Matrix m m ℂ →+* Matrix (m × n) (m × n) ℂ where
  toFun a := a ⊗ₖ (1 : Matrix n n ℂ)
  map_one' := one_kronecker_one
  map_mul' a b := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  map_zero' := zero_kronecker _
  map_add' a b := add_kronecker a b _

/-- An operator of the second part, as an operator of the pair. -/
def right (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Matrix n n ℂ →+* Matrix (m × n) (m × n) ℂ where
  toFun b := (1 : Matrix m m ℂ) ⊗ₖ b
  map_one' := one_kronecker_one
  map_mul' a b := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  map_zero' := kronecker_zero _
  map_add' a b := kronecker_add _ a b

theorem left_continuous : Continuous (left m n) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := left m n, map_add' := map_add _, map_smul' := fun c a => smul_kronecker c a _ } :
      Matrix m m ℂ →ₗ[ℝ] Matrix (m × n) (m × n) ℂ)

theorem right_continuous : Continuous (right m n) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := right m n, map_add' := map_add _, map_smul' := fun c a => kronecker_smul c _ a } :
      Matrix n n ℂ →ₗ[ℝ] Matrix (m × n) (m × n) ℂ)

/-- Without interaction the relation between readings is a product. -/
theorem turn_product (a : Matrix m m ℂ) (b : Matrix n n ℂ) (t : ℝ) :
    turn (a ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ b) t = turn a t ⊗ₖ turn b t := by
  have e : t • ((-Complex.I) • (a ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ b)) =
      left m n (t • ((-Complex.I) • a)) + right m n (t • ((-Complex.I) • b)) := by
    show _ = (t • ((-Complex.I) • a)) ⊗ₖ (1 : Matrix n n ℂ) +
      (1 : Matrix m m ℂ) ⊗ₖ (t • ((-Complex.I) • b))
    simp only [smul_kronecker, kronecker_smul, smul_add]
  have c : Commute (left m n (t • ((-Complex.I) • a))) (right m n (t • ((-Complex.I) • b))) := by
    show _ ⊗ₖ _ * _ ⊗ₖ _ = _ ⊗ₖ _ * _ ⊗ₖ _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  unfold turn
  rw [e, exp_add_of_commute c, ← map_exp ℝ (left m n) left_continuous,
    ← map_exp ℝ (right m n) right_continuous]
  show _ ⊗ₖ _ * _ ⊗ₖ _ = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **Without interaction every relation is a permitted frame.** -/
theorem law_local {X : Matrix (m × n) (m × n) ℂ} (h : X.IsHermitian) (free : NoInteraction X)
    (t : ℝ) : law h t ∈ locals m n := by
  rcases isEmpty_or_nonempty m with em | ⟨⟨o⟩⟩
  · exact ⟨1, one_mem _, 1, one_mem _, by ext ⟨i, _⟩; exact em.elim i⟩
  rcases isEmpty_or_nonempty n with en | ⟨⟨u⟩⟩
  · exact ⟨1, one_mem _, 1, one_mem _, by ext ⟨_, j⟩; exact en.elim j⟩
  obtain ⟨a, b, e⟩ := free
  have s := slices X o u fun i i' j j' => by
    rw [e]
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq]
    ring
  have ha : (Matrix.of fun i i' => X (i, u) (i', u)).IsHermitian := by
    ext i i'; exact h.apply _ _
  have hb : (Matrix.of (fun j j' => X (o, j) (o, j')) - X (o, u) (o, u) • 1).IsHermitian := by
    refine IsHermitian.sub (by ext j j'; exact h.apply _ _) ?_
    show _ = _
    rw [conjTranspose_smul, conjTranspose_one]
    congr 1
    exact h.apply _ _
  refine ⟨_, turn_unitary ha t, _, turn_unitary hb t, ?_⟩
  show turn X t = _
  conv_lhs => rw [s]
  exact turn_product _ _ t

/-! ## The order of the readings, from all solutions together -/

/-- The content of a block, as a number read off a unitary. -/
noncomputable def gap (u : unitaryGroup (m × n) ℂ) : ℝ := content (u : Matrix (m × n) (m × n) ℂ)

theorem gap_local (a : unitaryGroup (m × n) ℂ) (ha : a ∈ locals m n)
    (b : unitaryGroup (m × n) ℂ) (hb : b ∈ locals m n) (u : unitaryGroup (m × n) ℂ) :
    gap (a * u * b) = gap u := content_local ha hb _

/-- The content of a block depends only on how far apart the readings are. -/
theorem gap_law {X : Matrix (m × n) (m × n) ℂ} (h : X.IsHermitian) (s t : ℝ) :
    gap (law h s * (law h t)⁻¹) = content (turn X |s - t|) := by
  rw [law_block]
  show content (turn X (s - t)) = _
  rcases abs_choice (s - t) with e | e
  · rw [e]
  · rw [e, ← turn_star h, content_star]

/-- **Interacting parts give a separation that grows.** -/
theorem gap_grows {X : Matrix (m × n) (m × n) ℂ} (inter : ¬ NoInteraction X) :
    ∃ T > 0, StrictMonoOn (fun t => content (turn X t)) (Icc 0 T) := by
  apply climbs
  · exact fun t => joint_analytic _ t fun i k => entry_analytic X _ _ t
  · show joint _ = 0
    rw [joint_eq_zero]
    intro i j k l
    have kr : ∀ (i i' : m) (j j' : n), (1 : Matrix (m × n) (m × n) ℂ) (i, j) (i', j') =
        (1 : Matrix m m ℂ) i i' * (1 : Matrix n n ℂ) j j' := by
      intro i i' j j'
      rw [← one_kronecker_one]; rfl
    simp only [minor, realign, Matrix.of_apply, turn_zero, kr]
    ring
  · exact fun t => joint_nonneg _
  · exact fun e => inter (quiet X e)

/-- The rule: j is between i and k when it is nearer to both than they are
    to each other, where nearness is read off the blocks of the
    constraint. It does not mention X or any time. -/
noncomputable def between (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (K : Type*) : Order.Rule3 (locals m n) K := Order.nearer (locals m n) K gap gap_local

/-- **No interaction, no order.** Whatever the separations of the
    readings, no rule tells which of two comes first or which of three is
    in the middle. -/
theorem no_interaction_no_order {X : Matrix (m × n) (m × n) ℂ} (h : X.IsHermitian)
    (free : NoInteraction X) {K : Type*} [DecidableEq K] (t : K → ℝ) :
    (∀ (R : Order.Rule (locals m n) K) (l k : K),
      R.rel (fun k => law h (t k)) l k ↔ R.rel (fun k => law h (t k)) k l) ∧
    (∀ (R : Order.Rule3 (locals m n) K) (i j k : K), j ≠ k → i ≠ k →
      (R.rel (fun k => law h (t k)) i j k ↔ R.rel (fun k => law h (t k)) j i k)) := by
  have all : ∀ l k, law h (t l) * (law h (t k))⁻¹ ∈ locals m n := fun l k => by
    rw [law_block]; exact law_local h free _
  exact ⟨fun R l k => Order.no_order all R l k, fun R i j k jk ik => Order.no_between all R jk ik⟩

/-- **Interaction, and only interaction, gives the readings an order.**
    The two parts interact exactly when there is a range of separations
    in which the rule `between`, applied to the constraint, says that one
    reading lies between two others just when its time does. -/
theorem order_iff_interaction {X : Matrix (m × n) (m × n) ℂ} (h : X.IsHermitian) :
    ¬ NoInteraction X ↔ ∃ T > 0, ∀ (K : Type) (t : K → ℝ), (∀ k, t k ∈ Icc 0 T) → ∀ i j k,
      (between m n K).rel (fun k => law h (t k)) i j k ↔ Order.Btw t i j k := by
  constructor
  · intro inter
    obtain ⟨T, pos, grow⟩ := gap_grows inter
    refine ⟨T, pos, fun K t range i j k => ?_⟩
    have mem : ∀ a b, |t a - t b| ∈ Icc 0 T := fun a b =>
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(range a).1, (range b).2],
        by linarith [(range a).2, (range b).1]⟩⟩
    rw [Order.btw_iff]
    show gap _ < gap _ ∧ gap _ < gap _ ↔ _
    simp only [gap_law]
    rw [grow.lt_iff_lt (mem _ _) (mem _ _), grow.lt_iff_lt (mem _ _) (mem _ _)]
  · rintro ⟨T, pos, order⟩ free
    have o := order (Fin 3) ![0, T/2, T] (by
      intro k
      have := pos.le
      fin_cases k
      · exact ⟨le_refl _, this⟩
      · exact ⟨by show 0 ≤ T/2; linarith, by show T/2 ≤ T; linarith⟩
      · exact ⟨this, le_refl _⟩)
    have yes := (o 0 1 2).mpr (Or.inl ⟨by simp; linarith, by simp; linarith⟩)
    have := ((no_interaction_no_order h free (![0, T/2, T])).2 (between m n (Fin 3)) 0 1 2
      (by decide) (by decide)).mp yes
    rcases (o 1 0 2).mp this with ⟨a, _⟩ | ⟨a, _⟩
    · simp at a; linarith
    · simp at a; linarith

/-- **Equal durations can be read off too.** In a short enough range, two
    pairs of readings are equally far apart in time exactly when their
    blocks have the same content. -/
theorem durations {X : Matrix (m × n) (m × n) ℂ} (h : X.IsHermitian) (inter : ¬ NoInteraction X) :
    ∃ T > 0, ∀ (K : Type) (t : K → ℝ), (∀ k, t k ∈ Icc 0 T) → ∀ i j k l,
      gap (law h (t i) * (law h (t j))⁻¹) = gap (law h (t k) * (law h (t l))⁻¹) ↔
        |t i - t j| = |t k - t l| := by
  obtain ⟨T, pos, grow⟩ := gap_grows inter
  refine ⟨T, pos, fun K t range i j k l => ?_⟩
  have mem : ∀ a b, |t a - t b| ∈ Icc 0 T := fun a b =>
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(range a).1, (range b).2],
      by linarith [(range a).2, (range b).1]⟩⟩
  rw [gap_law, gap_law]
  exact grow.injOn.eq_iff (mem _ _) (mem _ _)

/-! ## The order of the readings, from one solution -/

/-- Vectors of the pair. -/
def Pair (m n : Type*) := m × n → ℂ

noncomputable instance : MulAction (unitaryGroup (m × n) ℂ) (Pair m n) where
  smul u ψ := (u : Matrix (m × n) (m × n) ℂ) *ᵥ ψ
  one_smul ψ := Matrix.one_mulVec ψ
  mul_smul u v ψ := (Matrix.mulVec_mulVec ψ (u : Matrix (m × n) (m × n) ℂ) v).symm

/-- A vector with no entanglement. -/
def product (a : m → ℂ) (b : n → ℂ) : Pair m n := fun x => a x.1 * b x.2

/-- How far a vector of the pair is from a product. For a vector of length
    one it is twice the difference between one and the purity of a part. -/
noncomputable def tangle (ψ : Pair m n) : ℝ := joint (Matrix.of fun i j => ψ (i, j))

/-- **Frames on the parts do not change the entanglement.** -/
theorem tangle_local (g : unitaryGroup (m × n) ℂ) (hg : g ∈ locals m n) (ψ : Pair m n) :
    tangle (g • ψ) = tangle ψ := by
  obtain ⟨a, ha, b, hb, e⟩ := hg
  have : (Matrix.of fun i j => (g • ψ) (i, j)) = a * (Matrix.of fun i j => ψ (i, j)) * bᵀ := by
    ext i j
    show ((g : Matrix (m × n) (m × n) ℂ) *ᵥ ψ) (i, j) = _
    rw [e]
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold tangle
  rw [this]
  apply joint_local
  · exact mem_unitaryGroup_iff'.mp ha
  · have : bᴴ * b = 1 := mem_unitaryGroup_iff'.mp hb
    show bᵀ * bᴴᵀ = 1
    rw [← transpose_mul, this, transpose_one]

theorem vector_deriv (X : Matrix (m × n) (m × n) ℂ) (ψ : Pair m n) (x : m × n) :
    HasDerivAt (fun t : ℝ => (turn X t *ᵥ ψ) x) ((-Complex.I) * (X *ᵥ ψ) x) 0 := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun y _ => (entry_deriv X x y).mul_const (ψ y)
  convert this using 1
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem vector_analytic (X : Matrix (m × n) (m × n) ℂ) (ψ : Pair m n) (x : m × n) (t : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => (turn X t *ᵥ ψ) x) t :=
  Finset.analyticAt_fun_sum _ fun y _ => (entry_analytic X x y t).mul analyticAt_const

/-- If a product vector stays a product for a while, the derivative of
    every minor vanishes. -/
theorem still_minor (X : Matrix (m × n) (m × n) ℂ) (a : m → ℂ) (b : n → ℂ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), tangle (turn X t *ᵥ product a b) = 0) (i k : m) (j l : n) :
    (X *ᵥ product a b) (i, j) * (a k * b l) + a i * b j * (X *ᵥ product a b) (k, l) =
      (X *ᵥ product a b) (i, l) * (a k * b j) + a i * b l * (X *ᵥ product a b) (k, j) := by
  set ψ := product a b with hψ
  have zero : ∀ᶠ t in 𝓝 (0 : ℝ), (turn X t *ᵥ ψ) (i, j) * (turn X t *ᵥ ψ) (k, l) -
      (turn X t *ᵥ ψ) (i, l) * (turn X t *ᵥ ψ) (k, j) = 0 := by
    filter_upwards [h] with t ht
    exact (joint_eq_zero _).mp ht i k j l
  have d := ((vector_deriv X ψ (i, j)).mul (vector_deriv X ψ (k, l))).sub
    ((vector_deriv X ψ (i, l)).mul (vector_deriv X ψ (k, j)))
  have z : HasDerivAt (fun t : ℝ => (turn X t *ᵥ ψ) (i, j) * (turn X t *ᵥ ψ) (k, l) -
      (turn X t *ᵥ ψ) (i, l) * (turn X t *ᵥ ψ) (k, j)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq zero
  have e := d.unique z
  simp only [turn_zero, Matrix.one_mulVec] at e
  have p : ∀ x y, ψ (x, y) = a x * b y := fun _ _ => rfl
  rw [p, p, p, p] at e
  linear_combination Complex.I * e + ((X *ᵥ ψ) (i, j) * (a k * b l) + a i * b j * (X *ᵥ ψ) (k, l) -
    ((X *ᵥ ψ) (i, l) * (a k * b j) + a i * b l * (X *ᵥ ψ) (k, j))) * Complex.I_sq

/-- **If no product vector becomes entangled, the parts do not interact.** -/
theorem all_still (X : Matrix (m × n) (m × n) ℂ)
    (h : ∀ a b, ∀ᶠ t in 𝓝 (0 : ℝ), tangle (turn X t *ᵥ product a b) = 0) : NoInteraction X := by
  rcases isEmpty_or_nonempty m with em | ⟨⟨o⟩⟩
  · exact ⟨0, 0, by ext ⟨i, _⟩; exact em.elim i⟩
  rcases isEmpty_or_nonempty n with en | ⟨⟨u⟩⟩
  · exact ⟨0, 0, by ext ⟨_, j⟩; exact en.elim j⟩
  have one : ∀ (p : m) (q : n) (x : m × n),
      (X *ᵥ product (Pi.single p 1) (Pi.single q 1)) x = X x (p, q) := by
    intro p q x
    simp [Matrix.mulVec, dotProduct, product, Fintype.sum_prod_type, Pi.single_apply]
  have addl : ∀ (a a' : m → ℂ) (b : n → ℂ) x, (X *ᵥ product (a + a') b) x =
      (X *ᵥ product a b) x + (X *ᵥ product a' b) x := by
    intro a a' b x
    have : product (a + a') b = (fun y : m × n => a y.1 * b y.2) + fun y => a' y.1 * b y.2 := by
      funext y; exact add_mul _ _ _
    rw [this, Matrix.mulVec_add]; rfl
  have addr : ∀ (a : m → ℂ) (b b' : n → ℂ) x, (X *ᵥ product a (b + b')) x =
      (X *ᵥ product a b) x + (X *ᵥ product a b') x := by
    intro a b b' x
    have : product a (b + b') = (fun y : m × n => a y.1 * b y.2) + fun y => a y.1 * b' y.2 := by
      funext y; exact mul_add _ _ _
    rw [this, Matrix.mulVec_add]; rfl
  -- entries that change both parts vanish
  have both : ∀ {i i' : m} {j j' : n}, i ≠ i' → j ≠ j' → X (i, j) (i', j') = 0 := by
    intro i i' j j' hi hj
    have := still_minor X _ _ (h (Pi.single i' 1) (Pi.single j' 1)) i i' j j'
    simpa [one, hi, hj] using this
  -- entries that change one part do not depend on the other
  have first : ∀ {i i' : m} (j l : n), i ≠ i' → X (i, j) (i', j) = X (i, l) (i', l) := by
    intro i i' j l hi
    by_cases hj : j = l
    · rw [hj]
    have := still_minor X _ _ (h (Pi.single i' 1) (Pi.single j 1 + Pi.single l 1)) i i' j l
    simp only [one, addr, both hi hj, both hi (Ne.symm hj)] at this
    simpa [hi, hj, Ne.symm hj] using this
  have second : ∀ {j j' : n} (i k : m), j ≠ j' → X (i, j) (i, j') = X (k, j) (k, j') := by
    intro j j' i k hj
    by_cases hi : i = k
    · rw [hi]
    have := still_minor X _ _ (h (Pi.single i 1 + Pi.single k 1) (Pi.single j' 1)) i k j j'
    simp only [one, addl, both hi hj, both (Ne.symm hi) hj] at this
    simpa [hj, hi, Ne.symm hi] using this
  -- the diagonal is a sum
  have diagonal : ∀ (i k : m) (j l : n),
      X (i, j) (i, j) + X (k, l) (k, l) = X (i, l) (i, l) + X (k, j) (k, j) := by
    intro i k j l
    by_cases hi : i = k
    · subst hi; ring
    by_cases hj : j = l
    · subst hj; ring
    have := still_minor X _ _
      (h (Pi.single i 1 + Pi.single k 1) (Pi.single j 1 + Pi.single l 1)) i k j l
    simp only [one, addl, addr, both hi hj, both hi (Ne.symm hj), both (Ne.symm hi) hj,
      both (Ne.symm hi) (Ne.symm hj)] at this
    simp [hi, hj, Ne.symm hi, Ne.symm hj] at this
    rw [first j l hi, first j l (Ne.symm hi), second i k hj, second i k (Ne.symm hj)] at this
    linear_combination this
  refine ⟨_, _, slices X o u fun i i' j j' => ?_⟩
  by_cases hi : i = i'
  · subst hi
    by_cases hj : j = j'
    · subst hj
      simp only [Matrix.one_apply_eq]
      linear_combination diagonal i o j u
    · simp only [Matrix.one_apply_eq, Matrix.one_apply_ne hj]
      rw [second i o hj]; ring
  · by_cases hj : j = j'
    · subst hj
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne hi]
      rw [first j u hi]; ring
    · simp only [Matrix.one_apply_ne hj, Matrix.one_apply_ne hi]
      rw [both hi hj]; ring

/-- The rule: sort the readings by how entangled the two parts are. -/
noncomputable def byTangle (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (K : Type*) : Order.HistoryRule (locals m n) (Pair m n) K :=
  Order.sorted (locals m n) (Pair m n) K tangle tangle_local

/-- Without interaction no solution whatever has an order. -/
theorem no_interaction_no_history {X : Matrix (m × n) (m × n) ℂ} (h : X.IsHermitian)
    (free : NoInteraction X) (ψ : Pair m n) {K : Type*} [DecidableEq K] (t : K → ℝ)
    (R : Order.HistoryRule (locals m n) (Pair m n) K) (l k : K) :
    R.rel (fun k => law h (t k) • ψ) l k ↔ R.rel (fun k => law h (t k) • ψ) k l := by
  refine Order.history_no_order (fun l k => ⟨law h (t l) * (law h (t k))⁻¹, ?_, ?_⟩) R l k
  · rw [law_block]; exact law_local h free _
  · rw [smul_smul, inv_mul_cancel_right]

/-- **One stationary state is enough.** The two parts interact exactly
    when some single solution puts its own readings in order: there is a
    range of separations in which the parts are more entangled at one
    reading than at another just when its time is later. -/
theorem one_solution {X : Matrix (m × n) (m × n) ℂ} (h : X.IsHermitian) :
    ¬ NoInteraction X ↔ ∃ (a : m → ℂ) (b : n → ℂ), ∃ T > 0, ∀ (K : Type) (t : K → ℝ),
      (∀ k, t k ∈ Icc 0 T) → ∀ l k,
        (byTangle m n K).rel (fun k => law h (t k) • product a b) l k ↔ t l < t k := by
  constructor
  · intro inter
    have : ∃ a b, ¬ ∀ᶠ t in 𝓝 (0 : ℝ), tangle (turn X t *ᵥ product a b) = 0 := by
      by_contra none
      push_neg at none
      exact inter (all_still X none)
    obtain ⟨a, b, moves⟩ := this
    obtain ⟨T, pos, grow⟩ := climbs (fun t => tangle (turn X t *ᵥ product a b))
      (fun t => joint_analytic _ t fun i k => vector_analytic X _ _ t)
      (by
        show joint _ = 0
        rw [joint_eq_zero]
        intro i j k l
        simp only [minor, Matrix.of_apply, turn_zero, Matrix.one_mulVec, product]
        ring)
      (fun t => joint_nonneg _) moves
    exact ⟨a, b, T, pos, fun K t range l k => grow.lt_iff_lt (range l) (range k)⟩
  · rintro ⟨a, b, T, pos, order⟩ free
    have o := order (Fin 2) ![0, T] (by
      intro k
      fin_cases k
      · exact ⟨le_refl _, pos.le⟩
      · exact ⟨pos.le, le_refl _⟩)
    have yes := (o 0 1).mpr (by simpa using pos)
    have no := (o 1 0).mp ((no_interaction_no_history h free _ ![0, T] _ 0 1).mp yes)
    exact absurd no (by simpa using pos.le)

#print axioms joint_nonneg
#print axioms joint_eq_zero
#print axioms joint_trace
#print axioms joint_local
#print axioms joint_star
#print axioms climbs
#print axioms turn_add
#print axioms turn_star
#print axioms law_block
#print axioms realign_local
#print axioms content_local
#print axioms content_star
#print axioms quiet
#print axioms turn_product
#print axioms law_local
#print axioms gap_law
#print axioms gap_grows
#print axioms no_interaction_no_order
#print axioms order_iff_interaction
#print axioms durations
#print axioms tangle_local
#print axioms all_still
#print axioms no_interaction_no_history
#print axioms one_solution
end Emerge
