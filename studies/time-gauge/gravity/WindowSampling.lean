import WindowSamplingDensity

/-! # Uniqueness from rotated integer frequencies

For each fixed positive offset j only the tail of the sequence
√(n²+j²) is required. Hence arbitrarily long compact windows are
admissible, provided one has a real derivative bound of exponential type.
-/
noncomputable section
open Filter
open scoped ContDiff Topology
namespace WindowSampling

private def radius (n j : ℕ) := Real.sqrt ((n:ℝ)^2 + (j:ℝ)^2)

private theorem band (n j : ℕ) (h : j^2 ≤ n) :
    (n:ℝ) ≤ radius n j ∧ radius n j < (n:ℝ)+1 := by
  have hj : (j:ℝ)^2 ≤ n := by exact_mod_cast h
  constructor
  · exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith [sq_nonneg (j:ℝ)])
  · exact (Real.sqrt_lt (by positivity) (by positivity)).mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private theorem radius_inj {n m j k : ℕ} (hj : j^2 ≤ n) (hk : k^2 ≤ m)
    (h : radius n j = radius m k) : n = m ∧ j = k := by
  obtain ⟨a,b⟩ := band n j hj
  obtain ⟨c,d⟩ := band m k hk
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | he | hgt
    · have : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m from hlt)
      linarith
    · exact he
    · have : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n from hgt)
      linarith
  subst m
  refine ⟨rfl,?_⟩
  unfold radius at h
  rw [Real.sqrt_inj (by positivity) (by positivity),add_right_inj,
    sq_eq_sq₀ (by positivity) (by positivity)] at h
  exact_mod_cast h

private theorem blocks {f : ℝ → ℝ} (hz : ∀ j : ℕ, 1 ≤ j → ∀ᶠ n : ℕ in atTop,
    f (radius n j) = 0) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℝ, S.card = N*M ∧
      (∀ y ∈ S, |y| ≤ 3*(N:ℝ)) ∧ (∀ y ∈ S, f y = 0) := by
  classical
  have tails : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range M, f (radius n (j+1)) = 0 :=
    (eventually_all_finset _).mpr (fun j _ => hz (j+1) (by omega))
  obtain ⟨a,ha⟩ := eventually_atTop.mp tails
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (M^2)] with N hn hm
  let P := Finset.range N ×ˢ Finset.range M
  let r := fun p : ℕ × ℕ => radius (N+p.1) (p.2+1)
  have spec (p : ℕ × ℕ) (hp : p ∈ P) :
      (p.2+1)^2 ≤ N+p.1 ∧ N+p.1+1 ≤ 3*N := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h₁ h₂
    have h := Nat.pow_le_pow_left (show p.2+1 ≤ M from h₂) 2
    omega
  have inj : Set.InjOn r (P : Set (ℕ × ℕ)) := by
    intro p hp q hq e
    obtain ⟨a,b⟩ := radius_inj (spec p hp).1 (spec q hq).1 e
    exact Prod.ext (Nat.add_left_cancel a) (Nat.add_right_cancel b)
  refine ⟨P.image r,?_,?_,?_⟩
  · rw [Finset.card_image_iff.mpr inj,Finset.card_product,Finset.card_range,Finset.card_range]
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := spec p hp
    obtain ⟨b,c⟩ := band _ _ h₁
    rw [abs_of_nonneg ((Nat.cast_nonneg (α := ℝ) _).trans b)]
    exact c.le.trans (by exact_mod_cast h₂)
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact ha (N+p.1) (by omega) p.2 (Finset.mem_product.mp hp).2

private theorem projection {F : ℝ → ℂ} (hs : ContDiff ℝ ∞ F)
    (P : ℂ →L[ℝ] ℝ) (n : ℕ) :
    iteratedDeriv n (P ∘ F) = P ∘ iteratedDeriv n F := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact (P.hasFDerivAt.comp_hasDerivAt x (hs.differentiable_iteratedDeriv n
      (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _)) x).hasDerivAt).deriv

/-- Each positive offset may discard its own finite set of low frequencies. -/
theorem unique_tails {F : ℝ → ℂ} (hs : ContDiff ℝ ∞ F)
    {A R : ℝ} (ha : 0 < A) (hr : 0 < R)
    (hb : ∀ (n : ℕ) (x : ℝ), ‖iteratedDeriv n F x‖ ≤ A * R^n * (1 + |x|)^3)
    (hz : ∀ j : ℕ, 1 ≤ j → ∀ᶠ n : ℕ in atTop,
      F (Real.sqrt ((n : ℝ)^2 + (j : ℝ)^2)) = 0) : F = 0 := by
  have vanish (P : ℂ →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖) : P ∘ F = 0 := by
    apply density_zero (P.contDiff.comp hs) ha hr
    · intro n x
      rw [projection hs,Function.comp_apply]
      exact (hP _).trans (hb n x)
    · apply blocks
      intro j hj
      filter_upwards [hz j hj] with n hn
      rw [Function.comp_apply,radius,hn,map_zero]
  funext x
  exact Complex.ext (congrFun (vanish Complex.reCLM Complex.abs_re_le_norm) x)
    (congrFun (vanish Complex.imCLM Complex.abs_im_le_norm) x)

/-- Rotated integer triangles determine an exponential-type window transform.
The samples with j = 0 can be omitted by using `unique_tails`. -/
theorem unique {F : ℝ → ℂ} (hs : ContDiff ℝ ∞ F)
    {A R : ℝ} (ha : 0 < A) (hr : 0 < R)
    (hb : ∀ (n : ℕ) (x : ℝ), ‖iteratedDeriv n F x‖ ≤ A * R^n * (1 + |x|)^3)
    (hz : ∀ n j : ℕ, 1 ≤ n → j^2 ≤ n →
      F (Real.sqrt ((n : ℝ)^2 + (j : ℝ)^2)) = 0) : F = 0 := by
  apply unique_tails hs ha hr hb
  intro j _
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (j^2)] with n hn hj
  exact hz n j hn hj

#print axioms unique_tails
#print axioms unique
end WindowSampling
