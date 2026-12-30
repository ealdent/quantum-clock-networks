import ModularTime.Decoder

/-! Direct Born rule for the fair hidden-order game. An outcome map can
depend on both labels for the upper bound. For the record lower bound it
is fixed. Complex spaces can be viewed as real inner-product spaces. -/
namespace ModularTime.Swap
open Real Finset
noncomputable section
variable {V W Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype Y]

structure Sign (A : V →ₗ[ℝ] V) : Prop where
  inv : ∀ x, A (A x) = x
  iso : ∀ x y, inner ℝ (A x) (A y) = inner ℝ x y

theorem Sign.norm {A : V →ₗ[ℝ] V} (a : Sign A) (x : V) : ‖A x‖ = ‖x‖ := by
  have s := a.iso x x
  simp only [real_inner_self_eq_norm_sq] at s
  nlinarith only [s, norm_nonneg (A x), norm_nonneg x]

def correct (A B : V →ₗ[ℝ] V) (x : V) (k : Outcome) (m : V →ₗ[ℝ] W) (t : Bool) :=
  if t then ‖m (test B k.2 (test A k.1 x))‖^2 else ‖m (test A k.1 (test B k.2 x))‖^2

def fair (A B : V →ₗ[ℝ] V) (x : V) (M : Outcome → Y → V →ₗ[ℝ] W)
    (τ : Y → Outcome → Bool) : ℝ := (∑ k, ∑ y, correct A B x k (M k y) (τ y k))/2

def top : ℝ := 1/2 + √3/4

def gap (A B : V →ₗ[ℝ] V) (x : V) (k : Outcome) (m : V →ₗ[ℝ] W) (t : Bool) :=
  m (common x (A x) (B x) (plus A B x) k) - (√3*bit t) • m (minus A B x)

theorem local_balance (A B : V →ₗ[ℝ] V) (x : V) (k : Outcome)
    (m : V →ₗ[ℝ] W) (t : Bool) :
    ‖gap A B x k m t‖^2 + 16*√3*correct A B x k m t =
    (1 + √3)*‖m (common x (A x) (B x) (plus A B x) k)‖^2 +
    (3 + √3)*‖m (minus A B x)‖^2 := by
  obtain ⟨f,g⟩ := expanded A B x k
  have h (i : Bool) : bit i ^ 2 = 1 := by cases i <;> norm_num [bit]
  cases t <;>
    simp only [gap, correct, Bool.false_eq_true, if_false, if_true, f, g, map_smul, map_add,
      map_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, h, norm_add_sq_real,
      norm_sub_sq_real, real_inner_smul_right, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] <;>
    norm_num [bit] <;> ring

theorem born_identity (A B : V →ₗ[ℝ] V) (a : Sign A) (b : Sign B)
    (x : V) (hx : ‖x‖ = 1) (M : Outcome → Y → V →ₗ[ℝ] W)
    (iso : ∀ k u, ∑ y, ‖M k y u‖^2 = ‖u‖^2) (τ : Y → Outcome → Bool) :
    32*√3*(top - fair A B x M τ) =
    (∑ k, ∑ y, ‖gap A B x k (M k y) (τ y k)‖^2) + 8*‖plus A B x‖^2 := by
  have h := sum_congr (s₁ := univ) rfl fun k _ =>
    sum_congr (s₁ := univ) rfl fun y _ => local_balance A B x k (M k y) (τ y k)
  simp only [sum_add_distrib, ← mul_sum, iso, common_sum, a.norm, b.norm, hx] at h
  have z := budget A B x a.norm b.norm
  rw [hx] at z
  rw [sum_const,card_univ] at h
  norm_num [Outcome] at h
  unfold top fair
  linarith only [h,z,congrArg (fun t : ℝ => √3*t) z, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem optimal (A B : V →ₗ[ℝ] V) (a : Sign A) (b : Sign B)
    (x : V) (hx : ‖x‖ = 1) (M : Outcome → Y → V →ₗ[ℝ] W)
    (iso : ∀ k u, ∑ y, ‖M k y u‖^2 = ‖u‖^2) (τ : Y → Outcome → Bool) :
    fair A B x M τ ≤ top ∧ (fair A B x M τ = top ↔
      plus A B x = 0 ∧ ∀ k y, gap A B x k (M k y) (τ y k) = 0) := by
  have e := born_identity A B a b x hx M iso τ
  have p : 0 < (32:ℝ)*√3 := by positivity
  let r k y := ‖gap A B x k (M k y) (τ y k)‖^2
  have h k y : 0 ≤ r k y := sq_nonneg _
  have f k : 0 ≤ ∑ y, r k y := sum_nonneg fun _ _ => h _ _
  have l : 0 ≤ ∑ k, ∑ y, r k y := sum_nonneg fun _ _ => f _
  have u : 0 ≤ 8 * ‖plus A B x‖^2 := by positivity
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right ((add_nonneg l u).trans e.ge) p), ?_⟩
  constructor
  · intro hit
    rw [hit,sub_self,mul_zero] at e
    have t : (∑ k, ∑ y, r k y) + 8*‖plus A B x‖^2 = 0 := e.symm
    have d : ∑ k, ∑ y, r k y = 0 := by linarith only [t,l,u]
    refine ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [l,t,u] :
      ‖plus A B x‖^2 = 0)), fun k y => ?_⟩
    have d' := (sum_eq_zero_iff_of_nonneg fun i _ => f i).mp d k (mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun i _ => h k i).mp d' y (mem_univ y)))
  · rintro ⟨hp, hg⟩
    simp [hg,hp] at e
    linarith

/-- No fixed classical record with fewer than six values attains the
optimum, for any pair of sharp signs, any ancillas and any input. -/
theorem minimum_record (A B : V →ₗ[ℝ] V) (a : Sign A) (b : Sign B)
    (x : V) (hx : ‖x‖ = 1) (M : Y → V →ₗ[ℝ] W)
    (iso : ∀ u v, ∑ y, inner ℝ (M y u) (M y v) = inner ℝ u v)
    (τ : Y → Outcome → Bool) (hit : fair A B x (fun _ => M) τ = top) :
    6 ≤ Fintype.card Y := by
  obtain ⟨z,h⟩ := (optimal A B a b x hx (fun _ => M)
    (fun _ u => by simpa only [real_inner_self_eq_norm_sq] using iso u u) τ).2.mp hit
  have v : B (A x) + A (B x) = 0 :=
    (smul_eq_zero.mp z).resolve_left (by norm_num)
  have v₁ : minus A B x = B (A x) := by
    rw [minus, eq_neg_of_add_eq_zero_left v]; module
  have v₂ : minus A B x = - A (B x) := by rw [v₁, eq_neg_of_add_eq_zero_left v]
  have t₁ : inner ℝ (minus A B x) x = inner ℝ (A x) (B x) := by
    rw [v₁, ← b.iso (A x) (B x), b.inv]
  have t₂ : inner ℝ (minus A B x) x = -inner ℝ (B x) (A x) := by
    rw [v₂, inner_neg_left, ← a.iso (B x) (A x), a.inv]
  have m : inner ℝ (minus A B x) x = 0 := by
    rw [real_inner_comm (A x) (B x)] at t₂
    linarith
  refine required M iso x (A x) (B x) (minus A B x) hx ((a.norm _).trans hx)
    ((b.norm _).trans hx) m ?_ ?_ τ ?_
  · rw [v₂, inner_neg_left, a.iso, real_inner_comm]
  · rw [v₁, b.iso, real_inner_comm]
  · intro y k
    simpa only [gap, z, sub_eq_zero] using h k y
end
end ModularTime.Swap
