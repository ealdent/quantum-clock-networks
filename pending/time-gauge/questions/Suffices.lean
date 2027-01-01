import Levels
import Departs
import Measured

/- One condition on the universe is enough: at least one of its states never comes back. -/
namespace Suffices
open Filter Typical Boundless Enough Bare Kasner Matrix
open scoped InnerProductSpace Topology

/-- If only numbers commute with some matrices, the same is so for all matrices close enough to them. -/
theorem close {m r : Type*} [Fintype m] [DecidableEq m] {o : m} {M : r → Matrix m m ℂ} (only : ∀ W : Matrix m m ℂ, (∀ i, W * M i = M i * W) → W o o = 0 → W = 0) {N : ℕ → r → Matrix m m ℂ} (l : ∀ i, Tendsto (fun n => N n i) atTop (𝓝 (M i))) :
    ∃ n, ∀ W : Matrix m m ℂ, (∀ i, W * N n i = N n i * W) → W o o = 0 → W = 0 := by
  by_contra bad
  push_neg at bad
  choose W com W0 ne using bad
  -- Make the counterexamples of size one. They have a limit, and this is a counterexample for `M`.
  let X : ℕ → m → m → ℂ := W
  let Y : ℕ → m → m → ℂ := fun n => ((‖X n‖ : ℂ))⁻¹ • X n
  have Y1 : ∀ n, Y n ∈ Metric.sphere (0 : m → m → ℂ) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ne n))]
  obtain ⟨Z, hZ, χ, mχ, lim⟩ := (isCompact_sphere (0 : m → m → ℂ) 1).tendsto_subseq Y1
  let Ym : ℕ → Matrix m m ℂ := fun n => ((‖X n‖ : ℂ))⁻¹ • W n
  let Zm : Matrix m m ℂ := Z
  have lim' : Tendsto (fun n => Ym (χ n)) atTop (𝓝 Zm) := lim
  have z : Zm = 0 := only Zm (fun i => by
    have a := (l i).comp mχ.tendsto_atTop
    refine tendsto_nhds_unique ((lim'.mul a).congr fun n => ?_) (a.mul lim')
    show ((‖X (χ n)‖ : ℂ))⁻¹ • W (χ n) * N (χ n) i = N (χ n) i * ((‖X (χ n)‖ : ℂ))⁻¹ • W (χ n)
    rw [smul_mul_assoc, mul_smul_comm, com]) (by
    have a : Tendsto (fun n => Ym (χ n) o o) atTop (𝓝 (Zm o o)) := ((continuous_id.matrix_elem o o).tendsto Zm).comp lim'
    refine tendsto_nhds_unique a (tendsto_const_nhds.congr fun n => ?_)
    show 0 = _ * W (χ n) o o
    rw [W0, mul_zero])
  have : Z = 0 := z
  rw [this, mem_sphere_zero_iff_norm, norm_zero] at hZ
  exact zero_ne_one hZ

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ}

/-- The state `x` never comes back: it becomes, in the long run, as different as possible from every given state. -/
def Gone (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (x : D) : Prop := ∀ y : D, Tendsto (fun t => ⟪ι y, V t (ι x)⟫_ℂ) (comap (fun t : ℝ => |t|) atTop) (𝓝 0)

theorem away {x : D} (l : Gone V ι x) {a : ℝ} (a0 : a ≠ 0) : Tendsto (fun n : ℕ => ⟪ι x, V (n * a) (ι x)⟫_ℂ) atTop (𝓝 0) := by
  refine (l x).comp (tendsto_comap_iff.mpr ?_)
  have : Tendsto (fun n : ℕ => (n : ℝ) * |a|) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr a0)
  refine this.congr fun n => ?_
  show _ = |(n : ℝ) * a|
  rw [abs_mul, Nat.abs_cast]

variable (w : World V ι U H ψ)
include w

/-- **In a universe that never comes back, a state that never changes has no finite length**, unless it is zero. -/
theorem unmeasured (l : Untold.Leaves V ι) (ne : ψ ≠ 0) : ¬Continuous ψ := fun c => by
  let Ψ : D →L[ℂ] ℂ := ⟨ψ, c⟩
  have M0 : 0 < ‖Ψ‖ := norm_pos_iff.mpr fun h => ne (LinearMap.ext fun x => DFunLike.congr_fun h x)
  -- A state `x` and the state that it has become are both seen, and in the long run they are at right angles to each other.
  have half : ∀ x : D, 2 * ‖ψ x‖ ^ 2 ≤ ‖Ψ‖ ^ 2 * ‖x‖ ^ 2 := fun x => by
    have a : ∀ t, (2 * ‖ψ x‖) ^ 2 ≤ ‖Ψ‖ ^ 2 * (2 * ‖x‖ ^ 2 + 2 * RCLike.re ⟪ι x, V t (ι x)⟫_ℂ) := fun t => by
      have b : ‖ψ (x + U t x)‖ ≤ ‖Ψ‖ * ‖x + U t x‖ := Ψ.le_opNorm _
      rw [map_add, w.still, ← two_mul, norm_mul, Complex.norm_ofNat] at b
      have n : ‖x + U t x‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * RCLike.re ⟪ι x, V t (ι x)⟫_ℂ := by
        rw [← ι.norm_map, map_add, w.stays, @norm_add_sq ℂ, (V t).norm_map, ι.norm_map]; ring
      rw [← n, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) b 2
    have nb : (comap (fun t : ℝ => |t|) atTop).NeBot := comap_neBot_iff.mpr fun s hs => by
      obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
      exact ⟨max b 0, hb _ (by rw [abs_of_nonneg (le_max_right _ _)]; exact le_max_left _ _)⟩
    have li : Tendsto (fun t => ‖Ψ‖ ^ 2 * (2 * ‖x‖ ^ 2 + 2 * RCLike.re ⟪ι x, V t (ι x)⟫_ℂ)) (comap (fun t : ℝ => |t|) atTop) (𝓝 (‖Ψ‖ ^ 2 * (2 * ‖x‖ ^ 2 + 2 * RCLike.re (0 : ℂ)))) :=
      (((RCLike.continuous_re.tendsto _).comp (l x x)).const_mul 2 |>.const_add _).const_mul _
    have := ge_of_tendsto' li a
    rw [map_zero, mul_zero, add_zero] at this
    linarith
  have : ‖Ψ‖ ≤ 3 / 4 * ‖Ψ‖ := Ψ.opNorm_le_bound (by positivity) fun x => by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := half x
    have e : (3 / 4 * ‖Ψ‖ * ‖x‖) ^ 2 = 9 / 16 * (‖Ψ‖ ^ 2 * ‖x‖ ^ 2) := by ring
    have p : 0 ≤ ‖Ψ‖ ^ 2 * ‖x‖ ^ 2 := by positivity
    show ‖ψ x‖ ^ 2 ≤ _
    rw [e]; linarith
  linarith

/-- Such a state has no sharp energy. -/
theorem not_number {x : D} (l : Gone V ι x) (x1 : ‖x‖ = 1) (μ : ℂ) : H x ≠ μ • ι x := fun q => by
  have x0 : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr fun h => by rw [h, norm_zero] at x1; exact zero_ne_one x1
  -- The energy is real, because the symmetry keeps lengths.
  have re : starRingEnd ℂ μ = μ := by
    have a := (w.energy x).inner ℂ (w.energy x)
    simp only [(V _).inner_map_map] at a
    have := a.unique (hasDerivAt_const _ _)
    rw [w.none, q, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, ι.inner_map_map, map_neg, Complex.conj_I] at this
    have s : ⟪x, x⟫_ℂ * (starRingEnd ℂ μ - μ) = 0 := by linear_combination -Complex.I * this + ⟪x, x⟫_ℂ * (starRingEnd ℂ μ - μ) * Complex.I_mul_I
    exact sub_eq_zero.mp ((mul_eq_zero.mp s).resolve_left x0)
  have d := Levels.drift w (x := x) (l := μ.re) (ε := 0) (by rw [q, Complex.conj_eq_iff_re.mp re, sub_self, norm_zero])
  have e : ∀ s, ‖⟪ι x, V s (ι x)⟫_ℂ‖ = ‖⟪x, x⟫_ℂ‖ := fun s => by
    have := d s
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    rw [this, inner_smul_right, norm_mul, phase_norm, one_mul, ι.inner_map_map]
  have := (away l one_ne_zero).norm
  simp only [e, norm_zero] at this
  exact x0 (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds this))

/-- **There is a question that leaves only numbers free**, made of one state at different readings. -/
theorem found {x : D} (l : Gone V ι x) (x1 : ‖x‖ = 1) (k : ℕ) : ∃ q : Fin (k + 2) → D, Good 0 (products V ι q) := by
  let e : Option (Fin (k + 2)) → ℕ := fun a => a.elim 0 fun i => i + 1
  have ie : Function.Injective e := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h (by simp [e])
    · exact absurd h (by simp [e])
    · have : (i : ℕ) + 1 = j + 1 := h
      exact congrArg some (Fin.ext (by omega))
  let T : Option (Fin (k + 2)) → ℝ := fun a => 3 ^ e a
  have ap : Tones.Apart T := Tones.powers e ie
  have iT := Levels.inj ap
  -- The state `x`, moved by `n * T a`.
  let q : ℕ → Fin (k + 2) → D := fun n i => ∑ a, Tones.part a i • U (n * T a) x
  have prod : ∀ n s i j, products V ι (q n) s i j = ∑ a, ∑ b, Tones.part a i * (Tones.part b j * ⟪ι x, V (s + n * T b - n * T a) (ι x)⟫_ℂ) := fun n s i j => by
    have cp : ∀ a (i : Fin (k + 2)), starRingEnd ℂ (Tones.part a i) = Tones.part a i := fun a i => by
      rcases a with _ | b
      · simp [Tones.part]
      · simp only [Tones.part]; split_ifs <;> simp
    show ⟪ι (∑ a, Tones.part a i • U (n * T a) x), V s (ι (∑ b, Tones.part b j • U (n * T b) x))⟫_ℂ = _
    rw [map_sum ι, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum ι, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul ι, map_smul ι, map_smul, inner_smul_left, inner_smul_right, cp, w.stays, w.stays, Untold.adj w, ← w.add, ← w.add, show -(n * T a) + s + n * T b = s + n * T b - n * T a by ring]
  have at_ : ∀ (σ : ℝ), Tendsto (fun n : ℕ => products V ι (q n) (n * σ)) atTop (𝓝 (∑ a, ∑ b, (if σ + T b - T a = 0 then (1 : ℂ) else 0) • vecMulVec (Tones.part a) (Tones.part b))) := fun σ => by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [prod, Matrix.sum_apply, smul_apply, vecMulVec_apply, smul_eq_mul]
    refine tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => ?_
    have g : Tendsto (fun n : ℕ => ⟪ι x, V (n * σ + n * T b - n * T a) (ι x)⟫_ℂ) atTop (𝓝 (if σ + T b - T a = 0 then 1 else 0)) := by
      have r : ∀ n : ℕ, (n : ℝ) * σ + n * T b - n * T a = n * (σ + T b - T a) := fun n => by ring
      simp only [r]
      by_cases h : σ + T b - T a = 0
      · rw [if_pos h]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [h, mul_zero, w.none, inner_self_eq_norm_sq_to_K, ι.norm_map, x1]; simp
      · rw [if_neg h]; exact away l h
    have := (g.const_mul (Tones.part b j)).const_mul (Tones.part a i)
    rwa [show Tones.part a i * (Tones.part b j * if σ + T b - T a = 0 then (1 : ℂ) else 0) = (if σ + T b - T a = 0 then (1 : ℂ) else 0) * (Tones.part a i * Tones.part b j) by ring] at this
  -- At the reading `0` and at the differences of the readings, one part of the products is left over.
  have zero : Tendsto (fun n : ℕ => products V ι (q n) 0) atTop (𝓝 (Tones.model T 0)) := by
    have this := at_ 0
    have r : ∑ a, ∑ b, (if 0 + T b - T a = 0 then (1 : ℂ) else 0) • vecMulVec (Tones.part (k := k) a) (Tones.part b) = Tones.model T 0 := Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_eq_single a (fun b _ h => by rw [if_neg fun z => h (iT (by linarith)), zero_smul]) (fun h => absurd (Finset.mem_univ _) h), if_pos (by ring), zero_mul, phase_zero]
    simpa only [mul_zero, r] using this
  have diff : ∀ a b, a ≠ b → Tendsto (fun n : ℕ => products V ι (q n) (n * (T a - T b))) atTop (𝓝 (vecMulVec (Tones.part a) (Tones.part b))) := fun a b h => by
    have this := at_ (T a - T b)
    have r : ∑ x, ∑ y, (if T a - T b + T y - T x = 0 then (1 : ℂ) else 0) • vecMulVec (Tones.part (k := k) x) (Tones.part y) = vecMulVec (Tones.part a) (Tones.part b) := by
      have un : ∀ x y, T a - T b + T y - T x = 0 → x = a ∧ y = b := fun x y z => ap a b x y h (by linarith)
      rw [Finset.sum_eq_single a (fun x _ n => Finset.sum_eq_zero fun y _ => by rw [if_neg fun z => n (un x y z).1, zero_smul]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single b (fun y _ n => by rw [if_neg fun z => n (un a y z).2, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), if_pos (by ring), one_smul]
    rwa [r] at this
  obtain ⟨δ, δ0, e₁, e₂, e₃⟩ := Tones.corners T
  choose b hb using fun d : Fin (k + 2) => exists_ne d
  have δ3 : -(δ * δ * δ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero δ0 δ0) δ0)
  obtain ⟨n, hn⟩ := close (o := 0) (M := fun d : Fin (k + 2) => (-(δ * δ * δ)) • vecMulVec (fun _ => 1) (Tones.part (some d)))
    (N := fun n d => done (products V ι (q n)) (n * (T none - T (some (b d)))) (n * (T (some d) - T (some (b d))))) (fun W com W0 => Tones.only (fun d => by
      have := com d
      rw [mul_smul_comm, smul_mul_assoc] at this
      exact smul_right_injective _ δ3 this) W0) (fun d => by
    have ad : Tendsto (fun n => (products V ι (q n) 0).adjugate) atTop (𝓝 (Tones.model T 0).adjugate) := ((continuous_id (X := Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)).matrix_adjugate.tendsto _).comp zero
    have p := ((ad.mul (diff none (some (b d)) (by simp))).mul (ad.mul (diff (some d) none (by simp)))).mul (ad.mul (diff (some (b d)) (some d) (by simpa using hb d)))
    have r : (Tones.model T 0).adjugate * vecMulVec (Tones.part none) (Tones.part (some (b d))) * ((Tones.model T 0).adjugate * vecMulVec (Tones.part (some d)) (Tones.part none)) *
        ((Tones.model T 0).adjugate * vecMulVec (Tones.part (some (b d))) (Tones.part (some d))) = (-(δ * δ * δ)) • vecMulVec (fun _ => 1) (Tones.part (some d)) := by
      rw [mul_vecMulVec _ (Tones.part none), mul_vecMulVec _ (Tones.part (some d)), mul_vecMulVec _ (Tones.part (some (b d))), vecMulVec_mul_vecMulVec, e₁, e₃ _ _ (hb d), vecMulVec_mul_vecMulVec, smul_dotProduct, e₂]
      ext i j
      simp only [vecMulVec_apply, smul_apply, smul_eq_mul, Pi.smul_apply]; ring
    rw [r] at p
    refine p.congr fun n => ?_
    unfold done; beta_reduce
    rw [show (n : ℝ) * (T (some d) - T (some (b d))) - n * (T none - T (some (b d))) = n * (T (some d) - T none) by ring, show -((n : ℝ) * (T (some d) - T (some (b d)))) = n * (T (some (b d)) - T (some d)) by ring])
  exact ⟨q n, fun W com W0 => hn W (fun d => com _ _) W0⟩

/-- A question that has something to do with a state that never comes back does not come back. -/
theorem far {x : D} (l : Gone V ι x) (x1 : ‖x‖ = 1) {k : ℕ} {c : Fin k → D} {i : Fin k} (h : ⟪c i, x⟫_ℂ ≠ 0) : Untold.Far V ι c := by
  obtain ⟨m, b, -, -, -, p⟩ := Untold.parts w c
  have as := asks w c
  have keep : ∀ i, ask V ι c 0 (ι (c i)) = ι (c i) := fun i => by
    show V 0 ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-0) (ι (c i)))) = _
    rw [neg_zero, w.none, w.none]
    exact Submodule.starProjection_eq_self_iff.mpr ⟨⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
  let φ : ℝ → ℂ := fun t => ⟪ι x, Untold.asked V ι c t (ι x)⟫_ℂ
  have φ0 : φ 0 ≠ 0 := fun z => h (by
    have e : φ 0 = ⟪ask V ι c 0 (ι x), ask V ι c 0 (ι x)⟫_ℂ := by rw [as.both, as.twice]; rfl
    have o : ask V ι c 0 (ι x) = 0 := inner_self_eq_zero.mp (e.symm.trans z)
    have f : ask V ι c 0 (ι (c i)) = ι (c i) := keep i
    rw [← ι.inner_map_map, ← f, as.both, o, inner_zero_right])
  have lim : Tendsto φ (comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
    have e : ∀ t, φ t = ∑ j, ⟪ι (b j), V (-t) (ι x)⟫_ℂ * starRingEnd ℂ ⟪ι (b j), V (-t) (ι x)⟫_ℂ := fun t => by
      show ⟪ι x, Untold.asked V ι c t (ι x)⟫_ℂ = _
      rw [p, ContinuousLinearMap.sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Untold.swap_apply, inner_smul_right, Untold.adj w, inner_conj_symm, Untold.adj w (-t), neg_neg]
    have r : Tendsto (fun t : ℝ => -t) (comap (fun t : ℝ => |t|) atTop) (comap (fun t : ℝ => |t|) atTop) := tendsto_comap_iff.mpr (tendsto_comap.congr fun t => (abs_neg t).symm)
    rw [funext e, show (0 : ℂ) = ∑ j : Fin m, 0 * starRingEnd ℂ 0 by simp]
    exact tendsto_finset_sum _ fun j _ => ((l (b j)).comp r).mul ((Complex.continuous_conj.tendsto 0).comp ((l (b j)).comp r))
  have p0 : 0 < ‖φ 0‖ / 2 := half_pos (norm_pos_iff.mpr φ0)
  have ev := lim.norm
  rw [norm_zero] at ev
  have ev := ev.eventually_lt_const p0
  rw [eventually_comap, eventually_atTop] at ev
  obtain ⟨T, hT⟩ := ev
  refine ⟨‖φ 0‖ / 2, p0, T, fun t ht => ?_⟩
  have s : ‖φ t‖ < ‖φ 0‖ / 2 := hT _ ht.le t rfl
  have up : ‖⟪ι x, (Untold.asked V ι c t - Untold.asked V ι c 0) (ι x)⟫_ℂ‖ ≤ ‖Untold.asked V ι c t - Untold.asked V ι c 0‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have := (Untold.asked V ι c t - Untold.asked V ι c 0).le_opNorm (ι x)
    rw [ι.norm_map, x1] at this ⊢
    linarith
  rw [ContinuousLinearMap.sub_apply, inner_sub_right, norm_sub_rev] at up
  have := norm_sub_norm_le (φ 0) (φ t)
  linarith

omit w in
/-- Near every question there is one that has something to do with the state `x`. -/
theorem touch {x : D} (x1 : ‖x‖ = 1) (k : ℕ) : IsOpen {c : Fin (k + 1) → D | ⟪c 0, x⟫_ℂ ≠ 0} ∧ Dense {c : Fin (k + 1) → D | ⟪c 0, x⟫_ℂ ≠ 0} := by
  refine ⟨isOpen_ne_fun (by fun_prop) continuous_const, fun c => ?_⟩
  by_cases h : ⟪c 0, x⟫_ℂ = 0
  · have t : Tendsto (fun s : ℝ => c + (s : ℂ) • (fun _ => x : Fin (k + 1) → D)) (𝓝[≠] 0) (𝓝 c) := by
      have : Continuous fun s : ℝ => c + (s : ℂ) • (fun _ => x : Fin (k + 1) → D) := by fun_prop
      have := this.tendsto 0
      rw [Complex.ofReal_zero, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    show ⟪c 0 + (s : ℂ) • x, x⟫_ℂ ≠ 0
    rw [inner_add_left, h, zero_add, inner_smul_left, inner_self_eq_norm_sq_to_K, x1, Complex.conj_ofReal]
    simpa using hs
  · exact subset_closure h

/-- **One state that never comes back is enough.** Take a universe in which at least one state never comes back: in the long run it becomes as different as possible from every given state. Take any state of this universe that never changes and
    has no finite length. Then near every question with `k + 2` "yes" states there is a question that tells time and law. -/
theorem enough (dense : DenseRange ι) (long : ¬Continuous ψ) {x : D} (l : Gone V ι x) (x1 : ‖x‖ = 1) (k : ℕ) : Dense {c : Fin (k + 2) → D | Tells V ι ψ c} := by
  obtain ⟨a, ha⟩ := found w l x1 k
  obtain ⟨b, hb⟩ := (endless dense long (fun μ => ⟨x, not_number w l x1 μ⟩) k).1.nonempty
  obtain ⟨op, de⟩ := touch x1 (k + 1)
  exact ((almost ha hb).1.inter_of_isOpen_right de op).mono fun c hc => tells w (far w l x1 hc.2) hc.1.1 hc.1.2

/-- The energy operator is symmetric. -/
theorem sym (x y : D) : ⟪ι x, H y⟫_ℂ = ⟪H x, ι y⟫_ℂ := by
  have a := (w.energy x).inner ℂ (w.energy y)
  simp only [(V _).inner_map_map] at a
  have := a.unique (hasDerivAt_const _ _)
  rw [w.none, w.none, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I] at this
  linear_combination Complex.I * this + (⟪ι x, H y⟫_ℂ - ⟪H x, ι y⟫_ℂ) * Complex.I_mul_I

/-- A universe with a state that never comes back has infinitely many states. -/
theorem big {x : D} (l : Gone V ι x) (x1 : ‖x‖ = 1) : ¬FiniteDimensional ℂ D := fun _ => by
  let b := stdOrthonormalBasis ℂ D
  have nb : (comap (fun t : ℝ => |t|) atTop).NeBot := comap_neBot_iff.mpr fun s hs => by
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
    exact ⟨max b 0, hb _ (by rw [abs_of_nonneg (le_max_right _ _)]; exact le_max_left _ _)⟩
  have e : ∀ t, ∑ i, ‖⟪ι (b i), V t (ι x)⟫_ℂ‖ ^ 2 = 1 := fun t => by
    have n : ‖U t x‖ = 1 := by rw [← ι.norm_map, w.stays, (V t).norm_map, ι.norm_map, x1]
    have := b.sum_sq_norm_inner_right (U t x)
    rw [n, one_pow] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [← w.stays, ι.inner_map_map]
  have li : Tendsto (fun t => ∑ i, ‖⟪ι (b i), V t (ι x)⟫_ℂ‖ ^ 2) (comap (fun t : ℝ => |t|) atTop) (𝓝 (∑ i : Fin (Module.finrank ℂ D), ‖(0 : ℂ)‖ ^ 2)) := tendsto_finset_sum _ fun i _ => ((l (b i)).norm).pow 2
  simp only [e] at li
  have := tendsto_nhds_unique li tendsto_const_nhds
  simp at this

/-- **A state of finite length.** The same holds if the state of the universe that never changes has a finite length. -/
theorem measured {Ψ : D} (e : ψ = innerₛₗ ℂ Ψ) (P : Ψ ≠ 0) (dense : DenseRange ι) {x : D} (l : Gone V ι x) (x1 : ‖x‖ = 1) (k : ℕ) : Dense {c : Fin (k + 2) → D | Tells V ι ψ c} := by
  subst e
  have h0 : H Ψ = 0 := by
    have o : ∀ y, ⟪ι y, H Ψ⟫_ℂ = 0 := fun y => by
      have a := (hasDerivAt_const (0 : ℝ) (ι Ψ)).inner ℂ (w.energy y)
      have c : ∀ t, ⟪ι Ψ, V t (ι y)⟫_ℂ = ⟪Ψ, y⟫_ℂ := fun t => by rw [← w.stays, ι.inner_map_map]; exact w.still t y
      simp only [c] at a
      have := a.unique (hasDerivAt_const _ _)
      rw [inner_zero_left, add_zero, inner_smul_right, sym w] at this
      have := (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
      rw [← inner_conj_symm, this, map_zero]
    have f : (fun v => ⟪v, H Ψ⟫_ℂ) = fun _ => 0 := dense.equalizer (by fun_prop) continuous_const (funext o)
    exact inner_self_eq_zero.mp (congrFun f _)
  -- The state `x` is at right angles to `Ψ`, because their product does not change.
  have nb : (comap (fun t : ℝ => |t|) atTop).NeBot := comap_neBot_iff.mpr fun s hs => by
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
    exact ⟨max b 0, hb _ (by rw [abs_of_nonneg (le_max_right _ _)]; exact le_max_left _ _)⟩
  have oz : ⟪Ψ, x⟫_ℂ = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun t => by rw [← w.stays, ι.inner_map_map]; exact (w.still t x).symm) (l Ψ)
  obtain ⟨a, ha⟩ := found w l x1 k
  obtain ⟨b, hb⟩ := Measured.found dense (sym w) h0 P (big w l x1) oz (not_number w l x1) k
  obtain ⟨op, de⟩ := touch x1 (k + 1)
  exact ((almost ha hb).1.inter_of_isOpen_right de op).mono fun c hc => tells w (far w l x1 hc.2) hc.1.1 hc.1.2

omit w in
/-- **The expanding universe of Kasner** never comes back. So in every state that obeys the equation of relativity `∑ y i ^ 2 = p ^ 2`, near every question there is one that tells time and law. -/
theorem kasner (n k : ℕ) {ψ : State (Departs.vol n) →ₗ[ℂ] ℂ} (ne : ψ ≠ 0) (on : ∀ x : State (Departs.vol n), (∀ p, Departs.cone n p = 0 → x p = 0) → ψ x = 0) :
    Dense {c : Fin (k + 2) → State (Departs.vol n) | Tells (flow (Departs.cone_cont n)) LinearIsometry.id ψ c} := by
  have w := world (μ := Departs.vol n) (Departs.cone_cont n) on
  have l := Departs.cone_leaves n
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by by_contra h; push_neg at h; exact ne (LinearMap.ext h)
  have x0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  exact enough w (fun x => subset_closure ⟨x, rfl⟩) (unmeasured w l ne) (x := ((‖x‖⁻¹ : ℝ) : ℂ) • x) (fun y => l y _)
    (by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x0)]) k

#print axioms close
#print axioms unmeasured
#print axioms not_number
#print axioms found
#print axioms far
#print axioms touch
#print axioms enough
#print axioms sym
#print axioms big
#print axioms measured
#print axioms kasner
end Suffices
