import Itself
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

/- **The life that remains.** Every quantum that leaves a black hole changes the hole, and so it changes the chances of the next quantum. This page takes this into account. The hole goes from state to state by chance, and the chances depend only on the state in which it is. The reading is the life that the hole has left on average. This reading shows the time during the whole life, up to the end, and its scatter is set by the most that a single quantum takes from the life that remains. -/
namespace Remaining
open scoped InnerProductSpace
open Overall Histories OneTime Realclocks Emission ContinuousLinearMap

section chance
variable {σ : Type*} [Fintype σ]

/-- **The chances of a hole that changes with every quantum.** The hole can be in the states `i`. A state may contain the energy, the spin, the charge, and also a list of everything that has come out so far. In a unit of time the hole goes from `i` to `j` with the chance `q i j`. The chance to find it in the state `i` at the time `t` is `p i t`. At the time zero it is in the state `a`. -/
structure Chances [DecidableEq σ] (p : σ → ℝ → ℝ) (q : σ → σ → ℝ) (a : σ) : Prop where
  start : ∀ i, p i 0 = if i = a then 1 else 0
  flow : ∀ i t, 0 ≤ t → HasDerivAt (p i) (∑ j, (p j t * q j i - p i t * q i j)) t
  pos : ∀ i t, 0 ≤ t → 0 ≤ p i t

/-- **The life that remains on average.** `h i` is the time that the hole still has on average when it is in the state `i`.

* `all`: in the state `a` it is the whole life `T`.
* `even`: as long as the hole is there, `h` falls on average by one unit in a unit of time.
* `ended`: when the hole is gone, nothing more happens.
* `spread`: the mean square of the jumps of `h` in a unit of time is at most `b`. -/
structure Life (q : σ → σ → ℝ) (h : σ → ℝ) (a : σ) (T b : ℝ) : Prop where
  all : h a = T
  even : ∀ i, h i ≠ 0 → ∑ j, q i j * (h i - h j) = 1
  ended : ∀ i, h i = 0 → ∀ j, q i j = 0
  spread : ∀ i, ∑ j, q i j * (h i - h j) ^ 2 ≤ b

/-- If no quantum adds to the life that remains, and none takes more than `s` from it, then `spread` holds with `b = s`. -/
theorem steps {q : σ → σ → ℝ} {h : σ → ℝ} {s : ℝ} (s0 : 0 ≤ s) (q0 : ∀ i j, 0 ≤ q i j) (even : ∀ i, h i ≠ 0 → ∑ j, q i j * (h i - h j) = 1) (ended : ∀ i, h i = 0 → ∀ j, q i j = 0) (one : ∀ i j, q i j ≠ 0 → 0 ≤ h i - h j ∧ h i - h j ≤ s) (i : σ) : ∑ j, q i j * (h i - h j) ^ 2 ≤ s := by
  have a : ∑ j, q i j * (h i - h j) ^ 2 ≤ s * ∑ j, q i j * (h i - h j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases z : q i j = 0
    · simp [z]
    · obtain ⟨u, w⟩ := one i j z
      have := mul_nonneg (mul_nonneg (q0 i j) u) (sub_nonneg.mpr w)
      nlinarith
  refine a.trans ?_
  by_cases z : h i = 0
  · simp [ended i z, s0]
  · rw [even i z, mul_one]

/-- The average of a quantity changes by what the jumps add to it. -/
theorem turned (p : σ → ℝ) (q : σ → σ → ℝ) (g : σ → ℝ) : ∑ i, (∑ j, (p j * q j i - p i * q i j)) * g i = ∑ i, p i * ∑ j, q i j * (g j - g i) := by
  have l : ∑ i, (∑ j, (p j * q j i - p i * q i j)) * g i = ∑ i, ∑ j, p j * q j i * g i - ∑ i, ∑ j, p i * q i j * g i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [l, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq σ] {p : σ → ℝ → ℝ} {q : σ → σ → ℝ} {a : σ} {h : σ → ℝ} {T b : ℝ}

/-- The chances add up to one at all times. -/
theorem Chances.total (c : Chances p q a) {t : ℝ} (t0 : 0 ≤ t) : ∑ i, p i t = 1 := by
  have d : ∀ u, 0 ≤ u → HasDerivAt (fun u => ∑ i, p i u) 0 u := fun u hu => by
    have e := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => c.flow i u hu
    have z := turned (fun i => p i u) q fun _ => 1
    simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] at z
    rwa [z] at e
  have k := constant_of_has_deriv_right_zero (f := fun u => ∑ i, p i u) (fun u hu => (d u hu.1).continuousAt.continuousWithinAt) (fun u hu => (d u hu.1).hasDerivWithinAt) t (Set.right_mem_Icc.mpr t0)
  beta_reduce at k
  rw [k]
  simp [c.start]

/-- **The scatter of the life that remains.** At the time `t` the hole should have the life `T - t` left. The mean square difference from this is at most `b t`. It holds during the whole life `T`, also close to the end, and also if the hole ends early by chance. -/
theorem Life.scatter (l : Life q h a T b) (c : Chances p q a) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : ∑ i, p i t * (T - h i - t) ^ 2 ≤ b * t := by
  have d : ∀ u, 0 ≤ u → HasDerivAt (fun u => ∑ i, p i u * (T - h i - u) ^ 2 - b * u) (∑ i, ((∑ j, (p j u * q j i - p i u * q i j)) * (T - h i - u) ^ 2 + p i u * (2 * (T - h i - u) * -1)) - b) u := fun u hu => by
    have e := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (c.flow i u hu).mul (((hasDerivAt_id u).const_sub (T - h i)).pow 2)
    have g := e.sub ((hasDerivAt_id u).const_mul b)
    simpa using g
  have n : ∀ u, 0 ≤ u → u ≤ T → ∑ i, ((∑ j, (p j u * q j i - p i u * q i j)) * (T - h i - u) ^ 2 + p i u * (2 * (T - h i - u) * -1)) - b ≤ 0 := fun u hu uT => by
    rw [Finset.sum_add_distrib, turned (fun i => p i u) q fun i => (T - h i - u) ^ 2, ← Finset.sum_add_distrib, sub_nonpos]
    calc _ ≤ ∑ i, p i u * b := Finset.sum_le_sum fun i _ => by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (c.pos i u hu)
          have e : ∑ j, q i j * ((T - h j - u) ^ 2 - (T - h i - u) ^ 2) = ∑ j, q i j * (h i - h j) ^ 2 + 2 * (T - h i - u) * ∑ j, q i j * (h i - h j) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [e]
          have s := l.spread i
          by_cases z : h i = 0
          · simp only [l.ended i z, zero_mul, Finset.sum_const_zero, z] at s ⊢
            linarith
          · rw [l.even i z]
            linarith
      _ = b := by rw [← Finset.sum_mul, c.total hu, one_mul]
  have m : AntitoneOn (fun u => ∑ i, p i u * (T - h i - u) ^ 2 - b * u) (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (fun u hu => (d u hu.1).continuousAt.continuousWithinAt) (fun u hu => ?_) fun u hu => ?_
    · rw [interior_Icc] at hu
      exact (d u hu.1.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [(d u hu.1.le).deriv]
      exact n u hu.1.le hu.2.le
  have k := m ⟨le_rfl, t0.trans tT⟩ ⟨t0, tT⟩ t0
  have z : ∑ i, p i 0 * (T - h i - 0) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
    rw [c.start]
    split_ifs with e
    · rw [e, l.all]; ring
    · rw [zero_mul]
  beta_reduce at k
  rw [z] at k
  linarith

/-- **There are such chances for every table `q`.** -/
theorem chances (q : σ → σ → ℝ) (q0 : ∀ i j, 0 ≤ q i j) (a : σ) : ∃ p, Chances p q a := by
  set c : ℝ := ∑ i, ∑ j, q i j with hc
  let L : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) :=
    { toFun := fun x i => ∑ j, x j * q j i + (c - ∑ j, q i j) * x i
      map_add' := fun x y => by ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r x => by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc]; congr 1; ring }
  let B : (σ → ℝ) →L[ℝ] (σ → ℝ) := LinearMap.toContinuousLinearMap L
  have hB : ∀ x i, B x i = ∑ j, x j * q j i + (c - ∑ j, q i j) * x i := fun _ _ => rfl
  have row : ∀ i, 0 ≤ c - ∑ j, q i j := fun i => sub_nonneg.mpr (Finset.single_le_sum (f := fun i => ∑ j, q i j) (fun i _ => Finset.sum_nonneg fun j _ => q0 i j) (Finset.mem_univ i))
  have keep : ∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ B x i := fun x hx i => by
    rw [hB]
    exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (q0 j i)) (mul_nonneg (row i) (hx i))
  have pow : ∀ C : (σ → ℝ) →L[ℝ] (σ → ℝ), (∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ C x i) → ∀ (n : ℕ) (x : σ → ℝ), (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ (C ^ n) x i := fun C hC n => by
    induction n with
    | zero => intro x hx i; simpa using hx i
    | succ n ih => intro x hx i; rw [pow_succ]; exact ih (C x) (hC x hx) i
  set e : σ → ℝ := fun i => if i = a then 1 else 0 with he
  have e0 : ∀ i, 0 ≤ e i := fun i => by rw [he]; beta_reduce; split_ifs <;> norm_num
  have ex : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ (NormedSpace.exp ℝ (t • B)) e i := fun t t0 i => by
    have s := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)
    have s' := s.mapL ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) ∘L (ContinuousLinearMap.apply ℝ (σ → ℝ) e))
    refine s'.nonneg fun n => ?_
    exact mul_nonneg (by positivity) (pow (t • B) (fun x hx i => mul_nonneg t0 (keep x hx i)) n e e0 i)
  refine ⟨fun i t => Real.exp (-(c * t)) * (NormedSpace.exp ℝ (t • B)) e i, fun i => by simp [he], fun i t _ => ?_, fun i t t0 => mul_nonneg (Real.exp_pos _).le (ex t t0 i)⟩
  have d1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B t
  have d2 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) ∘L (ContinuousLinearMap.apply ℝ (σ → ℝ) e)).hasFDerivAt.comp_hasDerivAt t d1)
  have d3 : HasDerivAt (fun t => (NormedSpace.exp ℝ (t • B)) e i) (B ((NormedSpace.exp ℝ (t • B)) e) i) t := d2
  have d4 : HasDerivAt (fun t => Real.exp (-(c * t))) (Real.exp (-(c * t)) * (-c)) t := by
    have := ((hasDerivAt_id t).const_mul c).neg.exp
    simpa using this
  refine (d4.mul d3).congr_deriv ?_
  rw [hB]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
  ring

end chance

section quantum
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {P : ℝ → σ → V →L[ℂ] V} {Φ : V} {p : σ → ℝ → ℝ} {q : σ → σ → ℝ} {a : σ} {h : σ → ℝ} {T b : ℝ}

/-- **A hole whose chances change with every quantum has a steady emission**, if the reading is the life that remains. Then the time `t` is expected exactly at the time `t`, and the scatter is at most `b T`. -/
theorem steady (l : Life q h a T b) (c : Chances p q a) (b0 : 0 ≤ b) (one : ‖Φ‖ = 1) (reads : ∀ t, 0 ≤ t → t < T → Reading (P t)) (seen : ∀ t, 0 ≤ t → t < T → ∀ i, ‖P t i Φ‖ ^ 2 = p i t) : Steady P (fun i => T - h i) Φ T (fun t => t) 1 (b * T) where
  one := one
  reads := reads
  rate := one_pos
  grows s t _ _ _ := by rw [one_mul]
  scatter t t0 tT := by
    calc _ = ∑ i, p i t * (T - h i - t) ^ 2 := Finset.sum_congr rfl fun i _ => by rw [seen t t0 tT, mul_comm]
      _ ≤ b * t := l.scatter c t0 tT.le
      _ ≤ b * T := mul_le_mul_of_nonneg_left tT.le b0

omit [Fintype σ] [DecidableEq σ] in
theorem error_eq (hT : 0 < T) (b0 : 0 ≤ b) : |2 * Real.pi / T| * √(b * T) / 1 = 2 * Real.pi * √(b / T) := by
  have r : 0 < √T := Real.sqrt_pos.mpr hT
  rw [abs_of_pos (by positivity), div_one, Real.sqrt_mul b0, Real.sqrt_div b0]
  have : √T * √T = T := Real.mul_self_sqrt hT.le
  field_simp
  linear_combination √b * this

/-- **The hole shows the time for its whole life.** The hand goes round once in the life `T`. At each time it points at the right angle, up to `2π √(b / T)`. By `steps`, `b` is at most the life that a single quantum takes away. So the error is small if each quantum takes only a small share of the life. -/
theorem error (l : Life q h a T b) (c : Chances p q a) (b0 : 0 ≤ b) (one : ‖Φ‖ = 1) (reads : ∀ t, 0 ≤ t → t < T → Reading (P t)) (seen : ∀ t, 0 ≤ t → t < T → ∀ i, ‖P t i Φ‖ ^ 2 = p i t) {t : ℝ} (t0 : 0 ≤ t) (tT : t < T) :
    ‖dial (P t) (fun i => T - h i) (fun t => t) T (2 * Real.pi / T) Φ - turn (2 * Real.pi / T * t) • Φ‖ ≤ 2 * Real.pi * √(b / T) :=
  ((steady l c b0 one reads seen).shows _ t0 tT).trans_eq (error_eq (t0.trans_lt tT) b0)

/-- The reading of the state of the hole, in the space with one basis vector for each state. -/
noncomputable def look (i : σ) : EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ :=
  LinearMap.toContinuousLinearMap { toFun := fun f => WithLp.toLp 2 fun j => (if j = i then 1 else 0) * f j, map_add' := fun f g => by ext j; simp [mul_add], map_smul' := fun c f => by ext j; simp }

theorem look_apply (i : σ) (f : EuclideanSpace ℂ σ) (j : σ) : look i f j = (if j = i then 1 else 0) * f j := rfl

theorem look_reading : Reading (look (σ := σ)) where
  apart i k hik v w := by
    simp only [PiLp.inner_apply, look_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases e : j = i
    · simp [e, hik]
    · simp [e]
  whole v := by
    ext j
    show EuclideanSpace.proj (𝕜 := ℂ) j (∑ i, look i v) = v j
    rw [map_sum]
    show ∑ i, (if j = i then 1 else 0) * v j = v j
    simp

/-- **Pure states with these chances.** For every table of chances there are one fixed state and movements `U t` that change no length, such that the state of the hole at the time `t` has exactly the chances `p i t`. So the assumptions of `steady` can be met, and hole and radiation together can be in one pure state. -/
theorem pure (c : Chances p q a) (T : ℝ) : ∃ (Φ : EuclideanSpace ℂ σ) (U : ℝ → EuclideanSpace ℂ σ ≃ₗᵢ[ℂ] EuclideanSpace ℂ σ), ‖Φ‖ = 1 ∧ ∀ t, 0 ≤ t → t < T → ∀ i, ‖back U look t i Φ‖ ^ 2 = p i t := by
  let w : ℝ → EuclideanSpace ℂ σ := fun t => WithLp.toLp 2 fun i => ((√(p i t) : ℝ) : ℂ)
  have wi : ∀ t i, ‖w t i‖ = √(p i t) := fun t i => by
    show ‖((√(p i t) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have w1 : ∀ t, 0 ≤ t → ‖w t‖ = 1 := fun t t0 => by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, one_pow, ← c.total t0]
    exact Finset.sum_congr rfl fun i _ => by rw [wi, Real.sq_sqrt (c.pos i t t0)]
  have move : ∀ t, 0 ≤ t → ∃ U : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ] EuclideanSpace ℂ σ, U (w 0) = w t := fun t t0 => by
    let A := LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℂ) (w 0) (w1 0 le_rfl)
    let L := (LinearIsometry.toSpanSingleton ℂ (EuclideanSpace ℂ σ) (w1 t t0)).comp A.symm.toLinearIsometry
    refine ⟨LinearIsometry.toLinearIsometryEquiv L.extend rfl, ?_⟩
    have e : A 1 = ⟨w 0, Submodule.mem_span_singleton_self _⟩ := by ext1; simp [A]
    have g := L.extend_apply ⟨w 0, Submodule.mem_span_singleton_self _⟩
    have k : L ⟨w 0, Submodule.mem_span_singleton_self _⟩ = w t := by
      rw [← e]
      simp [L]
    rw [k] at g
    exact g
  choose U hU using move
  refine ⟨w 0, fun t => if t0 : 0 ≤ t then U t t0 else LinearIsometryEquiv.refl ℂ _, w1 0 le_rfl, fun t t0 _ i => ?_⟩
  rw [back_apply, LinearIsometryEquiv.norm_map, dif_pos t0, hU, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i (fun j _ hj => by rw [look_apply, if_neg hj]; simp) (by simp), look_apply, if_pos rfl, one_mul, wi, Real.sq_sqrt (c.pos i t t0)]

end quantum

section hole
variable {N : ℕ} {T : ℝ}

/-- The life that remains when `n` of `N` quanta are out. Each quantum takes the same share of the entropy with it, and the entropy goes with the square of the energy. So the energy `E` that is left has the square `M² (1 - n / N)`. A hole of energy `E` that loses `k / E²` in a unit of time lives for `E³ / (3k)`, and this is `T (1 - n / N) ^ (3/2)`. -/
noncomputable def left (T : ℝ) (N : ℕ) (n : Fin (N + 1)) : ℝ := T * √(1 - n / N) ^ 3

/-- The chances of the next quantum. If `n` quanta are out, then the next one comes after the time `left n - left (n + 1)` on average. This time gets shorter and shorter, because the hole gets smaller and hotter. -/
noncomputable def next (T : ℝ) (N : ℕ) (i j : Fin (N + 1)) : ℝ := if (j : ℕ) = i + 1 then (left T N i - left T N j)⁻¹ else 0

/-- One quantum takes away a part of the life that remains, and never more than `3 T / (2 N)`. -/
theorem jump (hT : 0 < T) (hN : 0 < N) {i j : Fin (N + 1)} (e : (j : ℕ) = i + 1) : 0 < left T N i - left T N j ∧ left T N i - left T N j ≤ 3 / 2 * T / N := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have jN : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (e ▸ Nat.lt_succ_iff.mp j.2)
  have ej : ((j : ℕ) : ℝ) = (i : ℕ) + 1 := by exact_mod_cast e
  have a0 : (0 : ℝ) ≤ 1 - (i : ℕ) / N := by rw [sub_nonneg, div_le_one n0]; linarith
  have b0 : (0 : ℝ) ≤ 1 - (j : ℕ) / N := by rw [sub_nonneg, div_le_one n0, ej]; linarith
  have d : (1 - ((i : ℕ) : ℝ) / N) - (1 - ((j : ℕ) : ℝ) / N) = 1 / N := by rw [ej]; ring
  have dp : (0 : ℝ) < 1 / N := by positivity
  have x1 : √(1 - ((i : ℕ) : ℝ) / N) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [show (0 : ℝ) ≤ (i : ℕ) / N by positivity])
  have xy : √(1 - ((j : ℕ) : ℝ) / N) < √(1 - ((i : ℕ) : ℝ) / N) := Real.sqrt_lt_sqrt b0 (by linarith)
  have sx := Real.sq_sqrt a0
  have sy := Real.sq_sqrt b0
  have y0 := Real.sqrt_nonneg (1 - ((j : ℕ) : ℝ) / N)
  rw [left, left]
  set x := √(1 - ((i : ℕ) : ℝ) / N)
  set y := √(1 - ((j : ℕ) : ℝ) / N)
  have q : x ^ 2 - y ^ 2 = 1 / N := by rw [sx, sy, d]
  constructor
  · rw [← mul_sub]
    exact mul_pos hT (sub_pos.mpr (pow_lt_pow_left₀ xy y0 three_ne_zero))
  · have k : 2 * (x ^ 3 - y ^ 3) ≤ 3 * x * (x ^ 2 - y ^ 2) := by
      have : 3 * x * (x ^ 2 - y ^ 2) - 2 * (x ^ 3 - y ^ 3) = (x - y) ^ 2 * (x + 2 * y) := by ring
      nlinarith [mul_nonneg (sq_nonneg (x - y)) (show 0 ≤ x + 2 * y by linarith)]
    rw [q] at k
    have : x ^ 3 - y ^ 3 ≤ 3 / 2 * (1 / N) := by nlinarith
    calc T * x ^ 3 - T * y ^ 3 = T * (x ^ 3 - y ^ 3) := by ring
      _ ≤ T * (3 / 2 * (1 / N)) := by gcongr
      _ = _ := by ring

theorem next_pos (hT : 0 < T) (hN : 0 < N) (i j : Fin (N + 1)) : 0 ≤ next T N i j := by
  rw [next]
  split_ifs with e
  · exact (inv_pos.mpr (jump hT hN e).1).le
  · exact le_rfl

/-- The hole that gets smaller and hotter with every quantum meets the conditions of `Life`, and `b` is `3 T / (2 N)`. -/
theorem quanta (hT : 0 < T) (hN : 0 < N) : Life (next T N) (left T N) 0 T (3 / 2 * T / N) := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have last : ∀ i : Fin (N + 1), left T N i = 0 ↔ (i : ℕ) = N := fun i => by
    have iN : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp i.2
    have a0 : (0 : ℝ) ≤ 1 - (i : ℕ) / N := by rw [sub_nonneg, div_le_one n0]; exact iN
    rw [left, mul_eq_zero, or_iff_right hT.ne', pow_eq_zero_iff three_ne_zero, Real.sqrt_eq_zero a0, sub_eq_zero, eq_comm, div_eq_one_iff_eq n0.ne']
    exact Nat.cast_inj
  have even : ∀ i, left T N i ≠ 0 → ∑ j, next T N i j * (left T N i - left T N j) = 1 := fun i hi => by
    have l : (i : ℕ) + 1 < N + 1 := by
      have := Nat.lt_succ_iff.mp i.2
      have : (i : ℕ) ≠ N := fun e => hi ((last i).mpr e)
      omega
    rw [Finset.sum_eq_single ⟨i + 1, l⟩ (fun j _ hj => by rw [next, if_neg fun e => hj (Fin.ext e), zero_mul]) (by simp), next, if_pos rfl]
    exact inv_mul_cancel₀ (jump hT hN rfl).1.ne'
  have ended : ∀ i, left T N i = 0 → ∀ j, next T N i j = 0 := fun i hi j => by
    rw [next, if_neg]
    have := (last i).mp hi
    have := j.2
    omega
  refine ⟨by simp [left], even, ended, steps (by positivity) (next_pos hT hN) even ended fun i j z => ?_⟩
  rw [next] at z
  have e : (j : ℕ) = i + 1 := by
    by_contra e
    exact z (if_neg e)
  exact ⟨(jump hT hN e).1.le, (jump hT hN e).2⟩

/-- In numbers: the error is at most `8 / √N`. -/
theorem size (hT : 0 < T) (hN : 0 < N) : 2 * Real.pi * √(3 / 2 * T / N / T) ≤ 8 / √N := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have s0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr n0
  have e : 3 / 2 * T / N / T = 3 / 2 / N := by field_simp
  have a : √(3 / 2 : ℝ) ≤ 1.225 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [e, Real.sqrt_div (by norm_num), ← mul_div_assoc]
  gcongr
  nlinarith [Real.pi_lt_d2, Real.pi_pos, Real.sqrt_nonneg (3 / 2 : ℝ)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {P : ℝ → Fin (N + 1) → V →L[ℂ] V} {Φ : V} {p : Fin (N + 1) → ℝ → ℝ}

/-- **A black hole that evaporates completely is a clock, and alone it makes a time.** The hole sends out `N` quanta, one after the other, at random. Every quantum makes the hole smaller and hotter, and the next one then comes sooner on average. `T` is the average life. Nothing else is assumed about the scatter. Then:

* At each time of the life the hand made from the number of quanta outside points at the right angle, up to `8 / √N`.
* Let `K` be any number with `8 (K - 1) < √N`. Then there is a universe without outside time in which nothing changes, and its state is exactly an equal sum of `K` moments that can be told apart perfectly and that are made from the hand of the hole alone. The movement takes each exactly to the next. In every moment the hole shows this moment, up to `(4 (K - 1) + 1) 8 / √N + 2 / √K`. -/
theorem hole [Fact (0 < T)] (hN : 0 < N) (c : Chances p (next T N) 0) (one : ‖Φ‖ = 1) (reads : ∀ t, 0 ≤ t → t < T → Reading (P t)) (seen : ∀ t, 0 ≤ t → t < T → ∀ i, ‖P t i Φ‖ ^ 2 = p i t) :
    (∀ t, 0 ≤ t → t < T → ‖dial (P t) (fun i => T - left T N i) (fun t => t) T (2 * Real.pi / T) Φ - turn (2 * Real.pi / T * t) • Φ‖ ≤ 8 / √N) ∧
    ∀ K : ℕ, K ≠ 0 → 8 * ((K : ℝ) - 1) < √N → ∃ moment : ℝ → World (AddCircle T) V,
      (∀ t, slide t (same (T := T) Φ) = same Φ) ∧
      Orthonormal ℂ (fun k : Fin K => moment (2 * Real.pi * (k : ℕ) / K)) ∧
      same (T := T) Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t θ, slide t (moment θ) = moment (θ + 2 * Real.pi / T * t)) ∧
      ∀ θ, ‖whole (fun t => dial (P t) (fun i => T - left T N i) (fun t => t) T (2 * Real.pi / T)) (moment θ) - turn θ • moment θ‖ ≤ (4 * (K - 1) + 1) * (8 / √N) + 2 / √K := by
  have hT : 0 < T := Fact.out
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have b0 : (0 : ℝ) ≤ 3 / 2 * T / N := by positivity
  have l := quanta hT hN
  refine ⟨fun t t0 tT => (error l c b0 one reads seen t0 tT).trans (size hT hN), fun K hK fits => ?_⟩
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have s0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr n0
  have d : |2 * Real.pi / T| * √(3 / 2 * T / N * T) / 1 ≤ 8 / √N := (error_eq hT b0).trans_le (size hT hN)
  have f : (K - 1) * (|2 * Real.pi / T| * √(3 / 2 * T / N * T) / 1) < 1 := by
    refine (mul_le_mul_of_nonneg_left d (sub_nonneg.mpr k1)).trans_lt ?_
    rw [← mul_div_assoc, div_lt_one s0]
    linarith
  have h := steady l c b0 one reads seen
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := Itself.alone h (by positivity) ⟨1, by push_cast; field_simp⟩ hK rfl f
  refine ⟨_, a1, a2, a3, a4, fun θ => (a5 θ).trans ?_⟩
  gcongr
  linarith

/-- **There is such a hole, for every number of quanta.** Hole and radiation are in one pure state, and all assumptions of `hole` are met. -/
theorem possible (hT : 0 < T) (hN : 0 < N) : ∃ (p : Fin (N + 1) → ℝ → ℝ) (Φ : EuclideanSpace ℂ (Fin (N + 1))) (P : ℝ → Fin (N + 1) → EuclideanSpace ℂ (Fin (N + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 1))),
    Chances p (next T N) 0 ∧ ‖Φ‖ = 1 ∧ (∀ t, Reading (P t)) ∧ ∀ t, 0 ≤ t → t < T → ∀ i, ‖P t i Φ‖ ^ 2 = p i t := by
  obtain ⟨p, c⟩ := chances (next T N) (next_pos hT hN) 0
  obtain ⟨Φ, U, one, seen⟩ := pure c T
  exact ⟨p, Φ, back U look, c, one, fun t => look_reading.back U t, seen⟩

end hole

#print axioms steps
#print axioms turned
#print axioms Chances.total
#print axioms Life.scatter
#print axioms chances
#print axioms steady
#print axioms error_eq
#print axioms error
#print axioms look_apply
#print axioms look_reading
#print axioms pure
#print axioms jump
#print axioms next_pos
#print axioms quanta
#print axioms size
#print axioms hole
#print axioms possible
end Remaining
