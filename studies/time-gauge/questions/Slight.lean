import Routes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- If the clock acts on the rest only slightly, the route matters only slightly. A number in front of the whole state of the rest has no meaning, so two routes are compared up to such a number. -/
namespace Slight
open Carried Lawful Averaged Always Routes NormedSpace
open scoped InnerProductSpace

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] {h k : S →L[ℂ] S}

/-- As `Routes.drift`, with a number `z` taken off the commutator. -/
theorem drift (skew : ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) (T R : S →L[ℂ] S) (nT : R * h = h * R) (s : ℝ) : ‖T * exp ℝ (s • h) - exp ℝ (s • h) * T - s • (R * exp ℝ (s • h))‖ ≤ ‖T * h - h * T - R‖ * |s| := by
  have ex : ∀ s : ℝ, R * exp ℝ (s • h) = exp ℝ (s • h) * R := fun s => (((show Commute R h from nT).smul_right s).exp_right ℝ).eq
  let f : ℝ → S →L[ℂ] S := fun r => exp ℝ ((s - r) • h) * (T * exp ℝ (r • h)) - r • (R * exp ℝ (s • h))
  let f' : ℝ → S →L[ℂ] S := fun r => exp ℝ ((s - r) • h) * ((T * h - h * T - R) * exp ℝ (r • h))
  have join : ∀ r, exp ℝ ((s - r) • h) * exp ℝ (r • h) = exp ℝ (s • h) := fun r => ContinuousLinearMap.ext fun u => by
    rw [ContinuousLinearMap.mul_apply, ← flow_add, sub_add_cancel]
  have d : ∀ r, HasDerivAt f (f' r) r := fun r => by
    have a : HasDerivAt (fun r : ℝ => exp ℝ (r • h)) (h * exp ℝ (r • h)) r := hasDerivAt_exp_smul_const' h r
    have b : HasDerivAt (fun r : ℝ => exp ℝ ((s - r) • h)) (-(exp ℝ ((s - r) • h) * h)) r := (hasDerivAt_exp_smul_const h (s - r)).comp_const_sub s r
    refine ((b.mul (a.const_mul T)).sub ((hasDerivAt_id r).smul_const (R * exp ℝ (s • h)))).congr_deriv ?_
    have e : exp ℝ ((s - r) • h) * (R * exp ℝ (r • h)) = R * exp ℝ (s • h) := by rw [← mul_assoc, ← ex, mul_assoc, join]
    simp only [f']
    rw [sub_mul, mul_sub, e, one_smul]; noncomm_ring
  have bound : ∀ r, ‖f' r‖ ≤ ‖T * h - h * T - R‖ := fun r => by
    calc ‖f' r‖ ≤ ‖exp ℝ ((s - r) • h)‖ * (‖T * h - h * T - R‖ * ‖exp ℝ (r • h)‖) := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖T * h - h * T - R‖ * 1) := by gcongr <;> exact short skew _
      _ = _ := by ring
  have := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (fun r _ => (d r).hasDerivWithinAt) (fun r _ => bound r) (Set.mem_univ 0) (Set.mem_univ s)
  simp only [f, sub_self, sub_zero, zero_smul, exp_zero, one_mul, mul_one] at this
  rw [Real.norm_eq_abs] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; abel

noncomputable def phase (r t x : ℝ) : ℂ := Complex.exp (Complex.I * (r * x * t : ℝ))

theorem phase_norm (r t x : ℝ) : ‖phase r t x‖ = 1 := by unfold phase; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

theorem phase_deriv (r t s x : ℝ) : HasDerivAt (fun x => phase r t (s - x)) (phase r t (s - x) * -(Complex.I * r * t)) x := by
  have a : HasDerivAt (fun x : ℝ => Complex.I * ((r * (s - x) * t : ℝ) : ℂ)) (-(Complex.I * r * t)) x := by
    have b := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_sub (s : ℂ)).const_mul (Complex.I * r)).mul_const (t : ℂ)
    refine (b.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  exact a.cexp

theorem turned {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {h B : 𝔸} (sh : ∀ s : ℝ, ‖exp ℝ (s • h)‖ ≤ 1) {r t δ : ℝ} (one : ‖h * B - B * h - (Complex.I * r * t) • B‖ ≤ δ) (s : ℝ) :
    ‖exp ℝ (s • h) * B - phase r t s • (B * exp ℝ (s • h))‖ ≤ δ * |s| := by
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans one
  let f : ℝ → 𝔸 := fun x => phase r t (s - x) • (exp ℝ (x • h) * (B * exp ℝ ((s - x) • h)))
  let f' : ℝ → 𝔸 := fun x => phase r t (s - x) • (exp ℝ (x • h) * ((h * B - B * h - (Complex.I * r * t) • B) * exp ℝ ((s - x) • h)))
  have d : ∀ x, HasDerivAt f (f' x) x := fun x => by
    have a : HasDerivAt (fun x : ℝ => exp ℝ (x • h)) (exp ℝ (x • h) * h) x := hasDerivAt_exp_smul_const h x
    have b : HasDerivAt (fun x : ℝ => exp ℝ ((s - x) • h)) (-(h * exp ℝ ((s - x) • h))) x := (hasDerivAt_exp_smul_const' h (s - x)).comp_const_sub s x
    refine ((phase_deriv r t s x).smul (a.mul (b.const_mul B))).congr_deriv ?_
    simp only [f']
    rw [mul_smul, ← smul_add]
    congr 1
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, neg_smul]
    noncomm_ring
  have bound : ∀ x, ‖f' x‖ ≤ δ := fun x => by
    calc ‖f' x‖ = ‖exp ℝ (x • h) * ((h * B - B * h - (Complex.I * r * t) • B) * exp ℝ ((s - x) • h))‖ := by simp only [f']; rw [norm_smul, phase_norm, one_mul]
      _ ≤ ‖exp ℝ (x • h)‖ * (‖h * B - B * h - (Complex.I * r * t) • B‖ * ‖exp ℝ ((s - x) • h)‖) := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (δ * 1) := by gcongr <;> exact sh _
      _ = _ := by ring
  have := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (fun r _ => (d r).hasDerivWithinAt) (fun r _ => bound r) (Set.mem_univ 0) (Set.mem_univ s)
  have p0 : phase r t 0 = 1 := by simp [phase]
  have e₁ : f s = exp ℝ (s • h) * B := by simp only [f, sub_self, p0, one_smul, zero_smul, exp_zero, mul_one]
  have e₂ : f 0 = phase r t s • (B * exp ℝ (s • h)) := by simp only [f, sub_zero, zero_smul, exp_zero, one_mul]
  rwa [e₁, e₂, sub_zero, Real.norm_eq_abs] at this

/-- **Two laws in both orders, up to a number.** If the commutator is `i r` for a real number `r`, up to an error, then the two orders differ by the phase `i r s t`, up to the area times the error. -/
theorem area (sh : ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) (sk : ∀ u v, ⟪k u, v⟫_ℂ = -⟪u, k v⟫_ℂ) (r s t : ℝ) :
    ‖exp ℝ (s • h) * exp ℝ (t • k) - phase r t s • (exp ℝ (t • k) * exp ℝ (s • h))‖ ≤ ‖h * k - k * h - (Complex.I * r) • (1 : S →L[ℂ] S)‖ * |s| * |t| := by
  have a := drift sk h ((Complex.I * r) • 1) (by rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]) t
  have e : t • ((Complex.I * r) • (1 : S →L[ℂ] S) * exp ℝ (t • k)) = (Complex.I * r * t) • exp ℝ (t • k) := by
    rw [smul_mul_assoc, one_mul, ← Complex.coe_smul t, smul_smul, mul_comm]
  rw [e] at a
  exact (turned (short sh) a s).trans (le_of_eq (by ring))

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {E : ℝ → ℝ → J →ₗ[ℂ] J} {V W : ℝ → J →ₗᵢ[ℂ] J} {c : S →ₗᵢ[ℂ] J} {K L : S → J}

omit [CompleteSpace S] in
/-- **The curvature is a number, up to the strength of the interaction.** Split the changes that leave the question into a part of the clock alone, `A` and `B`, whose products tell nothing about the rest, and a part `A'` and
    `B'` made by the interaction. The commutator of the averaged energies differs from a number by at most `2 (a b' + a' b + a' b')`. -/
theorem slight (T : Two E V W c K L h k) {A A' B B' : S → J} (hA : ∀ u, K u - c (h u) = A u + A' u) (hB : ∀ u, L u - c (k u) = B u + B' u) {z : ℂ} (hz : ∀ u v, ⟪A u, B v⟫_ℂ = z * ⟪u, v⟫_ℂ)
    {a a' b b' : ℝ} (a0 : 0 ≤ a) (a0' : 0 ≤ a') (b0 : 0 ≤ b) (b0' : 0 ≤ b') (na : ∀ u, ‖A u‖ ≤ a * ‖u‖) (na' : ∀ u, ‖A' u‖ ≤ a' * ‖u‖) (nb : ∀ u, ‖B u‖ ≤ b * ‖u‖) (nb' : ∀ u, ‖B' u‖ ≤ b' * ‖u‖) :
    ‖h * k - k * h - (Complex.I * (2 * z.im : ℝ)) • (1 : S →L[ℂ] S)‖ ≤ 2 * (a * b' + a' * b + a' * b') := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set x := (h * k - k * h - (Complex.I * (2 * z.im : ℝ)) • (1 : S →L[ℂ] S)) v with hx
  by_cases o : ‖x‖ = 0
  · rw [o]; positivity
  have hz' : ∀ u v, ⟪B u, A v⟫_ℂ = starRingEnd ℂ z * ⟪u, v⟫_ℂ := fun u v => by rw [← inner_conj_symm, hz, map_mul, inner_conj_symm]
  have im : z - starRingEnd ℂ z = Complex.I * (2 * z.im : ℝ) := by rw [Complex.sub_conj]; push_cast; ring
  have e : ⟪x, x⟫_ℂ = (⟪A x, B' v⟫_ℂ + ⟪A' x, B v⟫_ℂ + ⟪A' x, B' v⟫_ℂ) - (⟪B x, A' v⟫_ℂ + ⟪B' x, A v⟫_ℂ + ⟪B' x, A' v⟫_ℂ) := by
    have : ⟪x, x⟫_ℂ = ⟪x, (h * k - k * h) v⟫_ℂ - Complex.I * (2 * z.im : ℝ) * ⟪x, v⟫_ℂ := by
      have y : x = (h * k - k * h) v - (Complex.I * (2 * z.im : ℝ)) • v := rfl
      have y := congrArg (fun y => ⟪x, y⟫_ℂ) y
      simp only [inner_sub_right, inner_smul_right] at y
      exact y
    rw [this, curve T, hA, hA, hB, hB, ← im]
    simp only [inner_add_left, inner_add_right, hz, hz']; ring
  have ip : ∀ {p q : J} {α β : ℝ}, 0 ≤ α → ‖p‖ ≤ α * ‖x‖ → ‖q‖ ≤ β * ‖v‖ → ‖⟪p, q⟫_ℂ‖ ≤ ‖x‖ * (α * β * ‖v‖) := fun {p q α β} h0 hp hq => by
    calc ‖⟪p, q⟫_ℂ‖ ≤ ‖p‖ * ‖q‖ := norm_inner_le_norm _ _
      _ ≤ (α * ‖x‖) * (β * ‖v‖) := by gcongr
      _ = _ := by ring
  have : ‖x‖ * ‖x‖ ≤ ‖x‖ * (2 * (a * b' + a' * b + a' * b') * ‖v‖) := by
    calc ‖x‖ * ‖x‖ = ‖⟪x, x⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
      _ ≤ (‖⟪A x, B' v⟫_ℂ‖ + ‖⟪A' x, B v⟫_ℂ‖ + ‖⟪A' x, B' v⟫_ℂ‖) + (‖⟪B x, A' v⟫_ℂ‖ + ‖⟪B' x, A v⟫_ℂ‖ + ‖⟪B' x, A' v⟫_ℂ‖) := by
        rw [e]; exact (norm_sub_le _ _).trans (add_le_add norm_add₃_le norm_add₃_le)
      _ ≤ (‖x‖ * (a * b' * ‖v‖) + ‖x‖ * (a' * b * ‖v‖) + ‖x‖ * (a' * b' * ‖v‖)) + (‖x‖ * (b * a' * ‖v‖) + ‖x‖ * (b' * a * ‖v‖) + ‖x‖ * (b' * a' * ‖v‖)) :=
        add_le_add (add_le_add (add_le_add (ip a0 (na x) (nb' v)) (ip a0' (na' x) (nb v))) (ip a0' (na' x) (nb' v))) (add_le_add (add_le_add (ip b0 (nb x) (na' v)) (ip b0' (nb' x) (na v))) (ip b0' (nb' x) (na' v)))
      _ = _ := by ring
  exact le_of_mul_le_mul_left this (lt_of_le_of_ne (norm_nonneg _) (Ne.symm o))

/-- **A slight interaction makes a slight difference between routes.** Up to one phase, two routes to the reading `(s, t)` differ by at most the area times `2 (a b' + a' b + a' b')`. -/
theorem routes (T : Two E V W c K L h k) {A A' B B' : S → J} (hA : ∀ u, K u - c (h u) = A u + A' u) (hB : ∀ u, L u - c (k u) = B u + B' u) {z : ℂ} (hz : ∀ u v, ⟪A u, B v⟫_ℂ = z * ⟪u, v⟫_ℂ)
    {a a' b b' : ℝ} (a0 : 0 ≤ a) (a0' : 0 ≤ a') (b0 : 0 ≤ b) (b0' : 0 ≤ b') (na : ∀ u, ‖A u‖ ≤ a * ‖u‖) (na' : ∀ u, ‖A' u‖ ≤ a' * ‖u‖) (nb : ∀ u, ‖B u‖ ≤ b * ‖u‖) (nb' : ∀ u, ‖B' u‖ ≤ b' * ‖u‖) (s t : ℝ) (u : S) :
    ‖right V W c h k s t u - phase (2 * z.im) t s • left V W c h k s t u‖ ≤ 2 * (a * b' + a' * b + a' * b') * |s| * |t| * ‖u‖ := by
  have ar := area T.skewV T.skewW (2 * z.im) (-s) (-t)
  rw [abs_neg, abs_neg, show phase (2 * z.im) (-t) (-s) = phase (2 * z.im) t s by unfold phase; congr 3; ring] at ar
  unfold left right
  rw [← map_smul, ← map_smul, ← map_smul, ← map_sub, ← map_sub, ← map_sub, (V s).norm_map, (W t).norm_map, c.norm_map]
  refine (ContinuousLinearMap.le_opNorm (exp ℝ (-s • h) * exp ℝ (-t • k) - phase (2 * z.im) t s • (exp ℝ (-t • k) * exp ℝ (-s • h))) u).trans ?_
  refine mul_le_mul_of_nonneg_right (ar.trans ?_) (norm_nonneg u)
  gcongr
  exact slight T hA hB hz a0 a0' b0 b0' na na' nb nb'

#print axioms area
#print axioms slight
#print axioms routes
end Slight
