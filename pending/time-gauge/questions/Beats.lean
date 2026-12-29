import Decided

/- A state that never comes back, read at even beats. The states that it has then are "yes" states of a question. This question leaves only numbers free. -/
namespace Beats
open Typical Untold Filter Boundless Bare Enough Matrix Polynomial
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {n : ℕ}

/-- The state `x` does not come back along any times. -/
def Away (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (x : D) : Prop := ∀ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop → ι x ∉ AllOrNone.Along V s

/-- What a polynomial in the step `V a` makes of the state `x`. -/
noncomputable def sum (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (a : ℝ) (x : D) (p : ℂ[X]) : J := aeval (R := ℂ) (A := J →ₗ[ℂ] J) (V a).toLinearMap p (ι x)

variable (w : World V ι U H ψ)
include w

theorem power (a : ℝ) (i : ℕ) (y : J) : ((V a).toLinearMap ^ i) y = V (i * a) y := by
  induction i generalizing y with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, w.none]; rfl
  | succ i h =>
    rw [pow_succ, Module.End.mul_apply, h]
    show V (i * a) (V a y) = _
    rw [← w.add]; congr 1; push_cast; ring_nf

theorem shift (a : ℝ) (x : D) (i : ℕ) (p : ℂ[X]) : V (i * a) (sum V ι a x p) = sum V ι a x (X ^ i * p) := by
  unfold sum
  rw [map_mul, Module.End.mul_apply, map_pow, aeval_X, power w]

/-- **A state that never comes back obeys no equation in its even steps.** -/
theorem free {x : D} (f : Away V ι x) {a : ℝ} (a0 : a ≠ 0) {p : ℂ[X]} (h : sum V ι a x p = 0) : p = 0 := by
  by_contra p0
  have x0 : ι x ≠ 0 := fun z => f (fun n => n) (tendsto_atTop_mono (fun n => le_abs_self _) tendsto_natCast_atTop_atTop) (by rw [z]; exact Submodule.zero_mem _)
  have lc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr p0
  let d := p.natDegree
  -- The steps below the degree are enough to make all later ones.
  let c : Fin d → D := fun i => U (i * a) x
  let K := LinearMap.range (put ι c).toLinearMap
  have mem : ∀ i : ℕ, i < d → V (i * a) (ι x) ∈ K := fun i hi => ⟨⟨c ⟨i, hi⟩, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩⟩, w.stays _ _⟩
  have top : V (d * a) (ι x) ∈ K := by
    unfold sum at h
    rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_range_succ] at h
    have e : p.leadingCoeff • V (d * a) (ι x) = -∑ i ∈ Finset.range d, p.coeff i • V (i * a) (ι x) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa only [LinearMap.smul_apply, power w] using h
    rw [← Submodule.smul_mem_iff _ lc, e]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (mem i (Finset.mem_range.mp hi)))
  have next : ∀ i : ℕ, i < d → V a (V (i * a) (ι x)) ∈ K := fun i hi => by
    rw [← w.add, show a + i * a = ((i + 1 : ℕ) : ℝ) * a by push_cast; ring]
    rcases Nat.lt_or_ge (i + 1) d with h | h
    · exact mem _ h
    · rw [show i + 1 = d by omega]; exact top
  have into : ∀ y ∈ K, V a y ∈ K := by
    rintro _ ⟨y, rfl⟩
    have : Yes c ≤ K.comap ((V a).toLinearMap ∘ₗ ι.toLinearMap) := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      show V a (ι (U (i * a) x)) ∈ K
      rw [w.stays]; exact next i i.2)
    exact this y.2
  haveI : FiniteDimensional ℂ K := LinearMap.finiteDimensional_range _
  have onto : ∀ y ∈ K, V (-a) y ∈ K := fun y hy => by
    let g : K →ₗ[ℂ] K := (V a).toLinearMap.restrict into
    have ig : Function.Injective g := fun u v e => Subtype.ext ((V a).injective (congrArg Subtype.val e))
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp ig ⟨y, hy⟩
    have hu' : V a u = y := congrArg Subtype.val hu
    rw [← hu', ← w.add, neg_add_cancel, w.none]
    exact u.2
  have same : asked V ι c a = asked V ι c 0 := by
    ext y
    show V a (K.starProjection (V (-a) y)) = V 0 (K.starProjection (V (-0) y))
    rw [neg_zero, w.none, w.none]
    have := AllOrNone.commute K (T := V (-a)) (T' := V a) (map_sub _) (fun u v => by have := adj w (-a) u v; rwa [neg_neg] at this) onto into y
    rw [this, ← w.add, add_neg_cancel, w.none]
  have nf : ¬Far V ι c := fun q => a0 (once w q same)
  obtain ⟨s, inf, hs⟩ := AllOrNone.returns w nf
  rcases Nat.eq_zero_or_pos d with z | pos
  · rw [z, Nat.cast_zero, zero_mul, w.none] at top
    obtain ⟨⟨y, my⟩, hy⟩ := top
    have y0 : y = 0 := by
      have e : Set.range c = ∅ := by
        haveI : IsEmpty (Fin d) := by rw [z]; infer_instance
        exact Set.range_eq_empty c
      unfold Yes at my
      rwa [e, Submodule.span_empty, Submodule.mem_bot] at my
    exact x0 (by rw [← hy]; show ι y = 0; rw [y0, map_zero])
  · have := hs ⟨0, pos⟩
    have e : ι (c ⟨0, pos⟩) = ι x := by
      show ι (U (((0 : ℕ) : ℝ) * a) x) = _
      rw [w.stays, Nat.cast_zero, zero_mul, w.none]
    rw [e] at this
    exact f s inf this

omit w in
/-- The polynomial with the coefficients `v`. -/
noncomputable def poly (v : Fin n → ℂ) : ℂ[X] := ∑ j, Polynomial.C (v j) * X ^ (j : ℕ)

omit w in
theorem coeff_lt (v : Fin n → ℂ) (i : Fin n) : (poly v).coeff i = v i := by
  unfold poly
  rw [finset_sum_coeff, Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro j _ h; rw [coeff_C_mul, coeff_X_pow, if_neg fun e => h (Fin.ext e.symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit w in
theorem coeff_ge (v : Fin n → ℂ) {i : ℕ} (h : n ≤ i) : (poly v).coeff i = 0 := by
  unfold poly
  rw [finset_sum_coeff]
  exact Finset.sum_eq_zero fun j _ => by rw [coeff_C_mul, coeff_X_pow, if_neg (by have := j.2; omega), mul_zero]

/-- **A state that never comes back makes questions that leave only numbers free.** Take the state at a few even beats, and let these be the "yes" states. -/
theorem good {x : D} (f : Away V ι x) {k : ℕ} {a : ℝ} (a0 : a ≠ 0) (touch : ∀ j : Fin (k + 1), ⟪ι x, V (j * a) (ι x)⟫_ℂ ≠ 0) : Good 0 (products V ι fun j : Fin (k + 1) => U (j * a) x) := by
  let c : Fin (k + 1) → D := fun j => U (j * a) x
  let S : (Fin (k + 1) → ℂ) → J := fun v => ∑ j, v j • ι (c j)
  have Sadd : ∀ u v, S (u + v) = S u + S v := fun u v => by simp only [S, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have Ssmul : ∀ (z : ℂ) v, S (z • v) = z • S v := fun z v => by simp only [S, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  have Ssub : ∀ u v, S (u - v) = S u - S v := fun u v => by simp only [S, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have Sp : ∀ v, S v = sum V ι a x (poly v) := fun v => by
    unfold sum poly
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, aeval_X, aeval_C, Module.End.mul_apply, power w]
    show _ = v j • V (j * a) (ι x)
    rw [← w.stays]
  have link : ∀ (i : ℕ) u v, V (i * a) (S v) = S u → X ^ i * poly v = poly u := fun i u v h => by
    refine sub_eq_zero.mp (free w f a0 ?_)
    rw [Sp, Sp, shift w] at h
    unfold sum at h ⊢
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  have inj : ∀ u v, S u = S v → u = v := fun u v h => funext fun i => by
    have := link 0 v u (by rw [Nat.cast_zero, zero_mul, w.none, h])
    rw [pow_zero, one_mul] at this
    rw [← coeff_lt u i, ← coeff_lt v i, this]
  let e : Fin (k + 1) → Fin (k + 1) → ℂ := fun j => Pi.single j 1
  have Se : ∀ j, S (e j) = V (j * a) (ι x) := fun j => by
    show ∑ i, (Pi.single j 1 : Fin (k + 1) → ℂ) i • ι (c i) = _
    rw [Finset.sum_eq_single j (fun i _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]
    exact w.stays _ _
  have Se0 : S (e 0) = ι x := by rw [Se]; show V (((0 : ℕ) : ℝ) * a) _ = _; rw [Nat.cast_zero, zero_mul, w.none]
  have x0 : ⟪ι x, ι x⟫_ℂ ≠ 0 := by have := touch 0; rwa [show (((0 : Fin (k + 1)) : ℕ) : ℝ) * a = 0 by simp, w.none] at this
  -- The products of the "yes" states have a determinant different from zero.
  have d : (products V ι c 0).det ≠ 0 := fun z => by
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.mpr z
    have : ∀ i, ⟪ι (c i), S v⟫_ℂ = 0 := fun i => by
      have := congrFun hv i
      show ⟪ι (c i), ∑ j, v j • ι (c j)⟫_ℂ = 0
      rw [inner_sum, ← show (products V ι c 0 *ᵥ v) i = 0 from this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, mul_comm]
      show _ = ⟪ι (c i), V 0 (ι (c j))⟫_ℂ * v j
      rw [w.none]
    have z : S v = 0 := inner_self_eq_zero.mp (show ⟪∑ i, v i • ι (c i), S v⟫_ℂ = 0 by
      rw [sum_inner]; exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, this, mul_zero])
    exact v0 (inj v 0 (by rw [z]; simp [S]))
  let T : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun s => (products V ι c 0).det⁻¹ • ((products V ι c 0).adjugate * products V ι c s)
  have q := asks w c
  have own : ∀ v, ask V ι c 0 (S v) = S v := fun v => by
    show V 0 ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-0) (S v))) = _
    rw [neg_zero, w.none, w.none]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨⟨c j, Submodule.subset_span ⟨j, rfl⟩⟩, rfl⟩)
  have go : ∀ s v, ask V ι c 0 (V s (S v)) = S (T s *ᵥ v) := fun s v => by
    show ask V ι c 0 (V s (∑ j, v j • ι (c j))) = ∑ i, (T s *ᵥ v) i • ι (c i)
    rw [map_sum, map_sum]
    have : ∀ j, ask V ι c 0 (V s (v j • ι (c j))) = ∑ i, (T s i j * v j) • ι (c i) := fun j => by
      have h := Bare.step w d 0 s j
      rw [sub_zero] at h
      rw [map_smul, map_smul, h, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [w.none, smul_smul, mul_comm]; rfl
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]; rfl
  have at_ : ∀ s y, ask V ι c s y = V s (ask V ι c 0 (V (-s) y)) := fun s y => by
    have := split w c s 0 y
    rwa [add_zero] at this
  have two : ∀ s v, ask V ι c 0 (ask V ι c s (S v)) = S ((T s * T (-s)) *ᵥ v) := fun s v => by rw [at_ s, go, go, mulVec_mulVec]
  -- The states of the question that are kept by asking at the reading `s` and again at `0` are those that have both readings.
  have kept : ∀ s v, (T s * T (-s)) *ᵥ v = v → ∃ u, S v = V s (S u) := fun s v h => by
    refine ⟨T (-s) *ᵥ v, ?_⟩
    let y := V s (S (T (-s) *ᵥ v))
    have hy : ask V ι c 0 y = S v := by show ask V ι c 0 (V s _) = _; rw [go, mulVec_mulVec, h]
    have le : ∀ r z, ‖ask V ι c r z‖ ≤ ‖z‖ := fun r z => by
      show ‖V r ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-r) z))‖ ≤ _
      rw [(V r).norm_map, ← (V (-r)).norm_map z]
      exact Submodule.norm_starProjection_apply_le _ _
    have ny : ‖y‖ ≤ ‖S v‖ := by
      show ‖V s (S (T (-s) *ᵥ v))‖ ≤ _
      rw [(V s).norm_map, ← go]
      exact (le _ _).trans (by rw [(V (-s)).norm_map])
    have o : ⟪ask V ι c 0 y, y - ask V ι c 0 y⟫_ℂ = 0 := by rw [q.both, map_sub, q.twice, sub_self, inner_zero_right]
    have py := norm_add_sq (𝕜 := ℂ) (ask V ι c 0 y) (y - ask V ι c 0 y)
    rw [o, add_sub_cancel, hy, map_zero, mul_zero, add_zero] at py
    have : ‖y - S v‖ = 0 := by
      have h₁ : ‖y‖ ^ 2 ≤ ‖S v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ny 2
      have h₂ : ‖y - S v‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact pow_eq_zero_iff two_ne_zero |>.mp h₂
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
  have keeps : ∀ s v u, S v = V s (S u) → (T s * T (-s)) *ᵥ v = v := fun s v u h => inj _ _ (by
    rw [← two, at_ s, h, ← w.add, neg_add_cancel, w.none, own, ← h, own])
  have low : ∀ (j : Fin (k + 1)) v, (T (j * a) * T (-(j * a))) *ᵥ v = v → ∀ i < j, v i = 0 := fun j v h i ij => by
    obtain ⟨u, hu⟩ := kept _ v h
    have := link j v u hu.symm
    rw [← coeff_lt v i, ← this, coeff_X_pow_mul', if_neg (by have : (i : ℕ) < j := ij; omega)]
  have high : ∀ (j : Fin (k + 1)) v, (T (-(((k - j : ℕ) : ℝ) * a)) * T (-(-(((k - j : ℕ) : ℝ) * a)))) *ᵥ v = v → ∀ i, j < i → v i = 0 := fun j v h i ij => by
    obtain ⟨u, hu⟩ := kept _ v h
    have l := link (k - j) u v (by rw [hu, ← w.add, add_neg_cancel, w.none])
    have co := congrArg (fun p => p.coeff (i + (k - j))) l
    simp only [coeff_X_pow_mul] at co
    have : (j : ℕ) < i := ij
    rw [← coeff_lt v i, co, coeff_ge u (by omega)]
  have fromK : ∀ j : Fin (k + 1), S (e j) = V (-(((k - j : ℕ) : ℝ) * a)) (S (e (Fin.last k))) := fun j => by
    rw [Se, Se, ← w.add]
    congr 1
    rw [Fin.val_last, Nat.cast_sub (Nat.lt_succ_iff.mp j.2)]; ring_nf
  intro W com W0
  have gen : ∀ (z : ℂ) (N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ), z ≠ 0 → W * (z • N) = (z • N) * W → W * N = N * W := fun z N z0 h => by
    rw [mul_smul_comm, smul_mul_assoc] at h
    exact smul_right_injective _ z0 h
  have co : ∀ s, W * (T s * T (-s)) = (T s * T (-s)) * W := fun s => by
    have h := com s s
    have r : done (products V ι c) s s = ((products V ι c 0).det * (products V ι c 0).det * (products V ι c 0).det) • (T s * T (-s)) := by
      have m : (products V ι c 0).adjugate * products V ι c s * ((products V ι c 0).adjugate * products V ι c (s - s)) = (products V ι c 0).det • ((products V ι c 0).adjugate * products V ι c s) := by
        rw [sub_self, adjugate_mul, mul_smul_comm, mul_one]
      show (products V ι c 0).adjugate * products V ι c s * ((products V ι c 0).adjugate * products V ι c (s - s)) * ((products V ι c 0).adjugate * products V ι c (-s)) = _
      rw [m, smul_mul_assoc, smul_mul_smul_comm, smul_smul]
      congr 1
      field_simp
    exact gen _ _ (mul_ne_zero (mul_ne_zero d d) d) (by rw [← r]; exact h)
  have pass : ∀ s v, (T s * T (-s)) *ᵥ v = v → (T s * T (-s)) *ᵥ (W *ᵥ v) = W *ᵥ v := fun s v h => by rw [mulVec_mulVec, ← co, ← mulVec_mulVec, h]
  -- So `W` multiplies each of the "yes" states by a number.
  have off : ∀ i j, i ≠ j → W i j = 0 := fun i j ij => by
    have col : ∀ i, (W *ᵥ e j) i = W i j := fun i => by show (W *ᵥ Pi.single j 1) i = _; rw [mulVec_single_one]; rfl
    rw [← col]
    rcases lt_or_gt_of_ne ij with h | h
    · exact low j _ (pass _ _ (keeps _ _ (e 0) (by rw [Se, Se0]))) i h
    · exact high j _ (pass _ _ (keeps _ _ _ (fromK j))) i h
  have dia : ∀ j, W *ᵥ e j = W j j • e j := fun j => funext fun i => by
    show (W *ᵥ Pi.single j 1) i = (W j j • (Pi.single j 1 : Fin (k + 1) → ℂ)) i
    rw [mulVec_single_one]
    by_cases h : i = j
    · subst h; simp
    · rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]; exact off i j h
  -- All these numbers are the same, because none of the states is at right angles to the first.
  let s₀ : ℝ := -(((k - (0 : Fin (k + 1)) : ℕ) : ℝ) * a)
  let N := T s₀ * T (-s₀)
  have flat : ∀ y, ⟪ι x, S (y - N *ᵥ y)⟫_ℂ = 0 := fun y => by
    have h : ask V ι c s₀ (ι x) = ι x := by
      rw [← Se0, fromK 0, at_, ← w.add, neg_add_cancel, w.none, own]
    have h0 : ask V ι c 0 (ι x) = ι x := by rw [← Se0, own]
    rw [Ssub, inner_sub_right, ← two, ← q.both, h0, ← q.both, h, sub_self]
  let M : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) :=
    { toFun := fun v => v - N *ᵥ v + v 0 • e 0
      map_add' := fun u v => by rw [mulVec_add, Pi.add_apply, add_smul]; abel
      map_smul' := fun z v => by rw [mulVec_smul, Pi.smul_apply, RingHom.id_apply, smul_add, smul_sub, smul_smul, smul_eq_mul] }
  have iM : Function.Injective M := (injective_iff_map_eq_zero M).mpr fun v h => by
    have h' : v - N *ᵥ v + v 0 • e 0 = 0 := h
    have v0 : v 0 = 0 := by
      have t := flat v
      rw [eq_neg_of_add_eq_zero_left h', ← neg_smul, Ssmul, Se0, inner_smul_right] at t
      exact neg_eq_zero.mp ((mul_eq_zero.mp t).resolve_right x0)
    rw [v0, zero_smul, add_zero] at h'
    funext i
    by_cases i0 : i = 0
    · rw [i0]; exact v0
    · exact high 0 v (sub_eq_zero.mp h').symm i (Fin.pos_of_ne_zero i0)
  have zero : ∀ j, W j j = 0 := fun j => by
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp iM (e j)
    have hv' : v - N *ᵥ v + v 0 • e 0 = e j := hv
    have h := dia j
    rw [← hv', mulVec_add, mulVec_sub, mulVec_smul, dia 0, W0, zero_smul, smul_zero, add_zero, mulVec_mulVec, co, ← mulVec_mulVec, hv'] at h
    have t := flat (W *ᵥ v)
    rw [h, Ssmul, Se, inner_smul_right] at t
    exact (mul_eq_zero.mp t).resolve_right (touch j)
  ext i j
  by_cases h : i = j
  · rw [h]; exact zero j
  · exact off i j h

variable [CompleteSpace J]

/-- If one question with finitely many "yes" states does not come back, some single state does not come back. -/
theorem single {m : ℕ} {f : Fin m → D} (far : Far V ι f) : ∃ x : D, Away V ι x := by
  classical
  obtain ⟨u, hu, h⟩ := AllOrNone.one w (Finset.univ.image fun i => ι (f i))
  have le : Submodule.span ℂ ((Finset.univ.image fun i => ι (f i) : Finset J) : Set J) ≤ LinearMap.range ι.toLinearMap := Submodule.span_le.mpr fun y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ⟨f i, rfl⟩
  obtain ⟨x, hx⟩ := le hu
  have hx : ι x = u := hx
  exact ⟨x, fun s inf hs => AllOrNone.not_far w inf (fun i => h s (by rw [← hx]; exact hs) _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) far⟩

/-- Then for every number of "yes" states there is a question that leaves only numbers free. -/
theorem found {m : ℕ} {f : Fin m → D} (far : Far V ι f) (k : ℕ) : ∃ q : Fin (k + 1) → D, Good 0 (products V ι q) := by
  obtain ⟨x, hx⟩ := single w far
  have x0 : ⟪ι x, ι x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr fun z => hx (fun n => n) (tendsto_atTop_mono (fun n => le_abs_self _) tendsto_natCast_atTop_atTop) (by rw [z]; exact Submodule.zero_mem _)
  have ev : ∀ᶠ a : ℝ in 𝓝 0, ∀ j : Fin (k + 1), ⟪ι x, V (j * a) (ι x)⟫_ℂ ≠ 0 := by
    rw [eventually_all]
    intro j
    have c : Continuous fun a : ℝ => ⟪ι x, V (j * a) (ι x)⟫_ℂ := continuous_const.inner ((w.cont (ι x)).comp (continuous_const.mul continuous_id))
    exact c.continuousAt.eventually_ne (by rw [mul_zero, w.none]; exact x0)
  obtain ⟨a, ha, a0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  exact ⟨_, good w hx a0 ha⟩

/-- **Time and law: from almost every question, or from none.** Take any universe with an energy operator, in any state that never changes. Either no time fits the bare readings of any question with finitely many "yes" states. Or near every
    question with two or more "yes" states there is one that tells time and law: it sees time, its bare readings fit this time and no other, up to the zero point, the unit and the direction, and they fix the law. -/
theorem all_or_none (dense : DenseRange ι) (state : Decided.State ψ) :
    (∀ (m : ℕ) (c : Fin m → D) (R : Type) (t : R → ℝ), Function.Bijective t → ¬∃ κ t', Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t') ∨
      ∀ k, Dense {c : Fin (k + 2) → D | Tells V ι ψ c} := by
  by_cases h : ∃ (m : ℕ) (c : Fin m → D), Far V ι c
  · obtain ⟨m, f, far⟩ := h
    refine Or.inr fun k => ?_
    obtain ⟨a, ha⟩ := found w far (k + 1)
    obtain ⟨b, hb⟩ := Decided.change w dense state far k
    exact Decided.one_each w far ha hb
  · push_neg at h
    exact Or.inl fun m c R t bij q => h m c ((Criterion.exactly w c bij).mp q)

/-- **When does time come out of the questions for ever?** If and only if at least one state of the universe never comes back. Then near every question with two or more "yes" states there is one that tells time and law. -/
theorem exactly (dense : DenseRange ι) (state : Decided.State ψ) : (∃ x : D, Away V ι x) ↔ ∀ k, Dense {c : Fin (k + 2) → D | Tells V ι ψ c} := by
  refine ⟨fun ⟨x, hx⟩ k => ?_, fun h => ?_⟩
  · have far : Far V ι (fun _ : Fin 1 => x) := by
      by_contra n
      obtain ⟨s, inf, hs⟩ := AllOrNone.returns w n
      exact hx s inf (hs 0)
    obtain ⟨a, ha⟩ := found w far (k + 1)
    obtain ⟨b, hb⟩ := Decided.change w dense state far k
    exact Decided.one_each w far ha hb
  · obtain ⟨c, hc⟩ := (h 0).nonempty
    obtain ⟨⟨κ, f⟩, -⟩ := hc.2.1 ℝ id Function.bijective_id
    exact single w ((Criterion.exactly w c Function.bijective_id).mp ⟨κ, id, f⟩)

#print axioms free
#print axioms good
#print axioms single
#print axioms found
#print axioms all_or_none
#print axioms exactly
end Beats
