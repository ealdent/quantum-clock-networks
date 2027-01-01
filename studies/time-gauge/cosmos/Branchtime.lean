import Branches

/- **Each of the two parts follows Schrödinger's equation, because what passes over turns quickly and averages out.**

**What is proved** (`near`). Take a pair as in `Branches`, and let `v` begin like `x` and follow Schrödinger's equation exactly. Then `x` and `v` differ by at most a number times `1 / K`. The number holds the energy of the content, how much passes over, and the slopes of these in the size. It does not hold `K`. Nothing is asked of the two parts except that their weight stays below `N`.

**Why it works.** The quickly turning term is the slope of a small one, called `ripple` here, plus a rest that is small as well. This is integration by parts. It is the usual way to find such errors (Olver's book of 1974 has it for single equations).

What this does not show. That the weight stays below some `N` is shown in `Sizeweight`. -/
namespace Branchtime
open scoped InnerProductSpace
open Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The part of the passing that can be taken out of the equation, because its phase turns quickly. -/
noncomputable def ripple (K : ℝ) (p : ℝ → ℝ) (D : ℝ → W →L[ℂ] W) (y : ℝ → W) (a : ℝ) : W := (((2 * K * p a)⁻¹ : ℝ) : ℂ) • D a (y a)

/-- Its slope. -/
noncomputable def rippleS (K : ℝ) (p p₁ : ℝ → ℝ) (D D₁ : ℝ → W →L[ℂ] W) (y y' : ℝ → W) (a : ℝ) : W :=
  ((-(2 * K * p₁ a) / (2 * K * p a) ^ 2 : ℝ) : ℂ) • D a (y a) + (((2 * K * p a)⁻¹ : ℝ) : ℂ) • (D₁ a (y a) + D a (y' a))

theorem ripple_moves {K : ℝ} (K0 : 0 < K) {p p₁ : ℝ → ℝ} {D D₁ : ℝ → W →L[ℂ] W} {y y' : ℝ → W} {a : ℝ} (p0 : p a ≠ 0) (dp : HasDerivAt p (p₁ a) a) (dD : HasDerivAt D (D₁ a) a) (dy : HasDerivAt y (y' a) a) :
    HasDerivAt (ripple K p D y) (rippleS K p p₁ D D₁ y y' a) a := by
  have n : 2 * K * p a ≠ 0 := mul_ne_zero (by positivity) p0
  have i : HasDerivAt (fun a => (((2 * K * p a)⁻¹ : ℝ) : ℂ)) ((-(2 * K * p₁ a) / (2 * K * p a) ^ 2 : ℝ) : ℂ) a := ((dp.const_mul (2 * K)).inv n).ofReal_comp
  have e : HasDerivAt (fun a => D a (y a)) (D₁ a (y a) + D a (y' a)) a := by
    have u : HasDerivAt (fun a => (D a).restrictScalars ℝ) ((D₁ a).restrictScalars ℝ) a := (restrictScalarsL ℂ W W ℝ ℝ).hasFDerivAt.comp_hasDerivAt a dD
    exact u.clm_apply dy
  refine (i.smul e).congr_deriv ?_
  rw [rippleS, add_comm]

theorem turned {K : ℝ} {σ p : ℝ → ℝ} {D : ℝ → W →L[ℂ] W} {y : ℝ → W} {a : ℝ} {z' : W} (K0 : 0 < K) (p0 : p a ≠ 0) (dσ : HasDerivAt σ (p a) a) (dz : HasDerivAt (ripple K p D y) z' a) :
    HasDerivAt (fun a => turn (K * (2 * σ a)) • ripple K p D y a) (Complex.I • turn (K * (2 * σ a)) • D a (y a) + turn (K * (2 * σ a)) • z') a := by
  have t : HasDerivAt (fun a => turn (K * (2 * σ a))) ((2 * p a) • (Complex.I * K * turn (K * (2 * σ a)))) a :=
    HasDerivAt.scomp (g₁ := fun x : ℝ => turn (K * x)) a (Anyroom.turn_moves K (2 * σ a)) (dσ.const_mul 2)
  refine (t.smul dz).congr_deriv ?_
  rw [add_comm]
  congr 1
  rw [ripple, smul_smul, smul_smul, Complex.real_smul]
  congr 1
  have kn : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  have pn : (p a : ℂ) ≠ 0 := by exact_mod_cast p0
  push_cast
  field_simp

/-- How large the ripple is. -/
theorem ripple_le {K δ c Y : ℝ} (K0 : 0 < K) (δ0 : 0 < δ) {p : ℝ → ℝ} {D : ℝ → W →L[ℂ] W} {y : ℝ → W} {a : ℝ} (low : δ ≤ |p a|) (hD : ‖D a‖ ≤ c) (hy : ‖y a‖ ≤ Y) :
    ‖ripple K p D y a‖ ≤ c * Y / (2 * δ) / K := by
  have c0 := (norm_nonneg _).trans hD
  have Y0 := (norm_nonneg _).trans hy
  have pp : 0 < |p a| := δ0.trans_le low
  rw [ripple, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos (by positivity : 0 < 2 * K)]
  calc (2 * K * |p a|)⁻¹ * ‖D a (y a)‖ ≤ (2 * K * δ)⁻¹ * (c * Y) :=
        mul_le_mul (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left low (by positivity))) ((D a).le_opNorm _ |>.trans (mul_le_mul hD hy (norm_nonneg _) c0)) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- How large the slope of the ripple is. -/
theorem rippleS_le {K δ c c₁ P Y Y' : ℝ} (K0 : 0 < K) (δ0 : 0 < δ) {p p₁ : ℝ → ℝ} {D D₁ : ℝ → W →L[ℂ] W} {y y' : ℝ → W} {a : ℝ} (low : δ ≤ |p a|) (hP : |p₁ a| ≤ P) (hD : ‖D a‖ ≤ c) (hD₁ : ‖D₁ a‖ ≤ c₁) (hy : ‖y a‖ ≤ Y) (hy' : ‖y' a‖ ≤ Y') :
    ‖rippleS K p p₁ D D₁ y y' a‖ ≤ (P / (2 * δ ^ 2) * (c * Y) + (c₁ * Y + c * Y') / (2 * δ)) / K := by
  have c0 := (norm_nonneg _).trans hD
  have c10 := (norm_nonneg _).trans hD₁
  have Y0 := (norm_nonneg _).trans hy
  have Y0' := (norm_nonneg _).trans hy'
  have P0 := (abs_nonneg _).trans hP
  have pp : 0 < |p a| := δ0.trans_le low
  have i : |(2 * K * p a)⁻¹| ≤ (2 * K * δ)⁻¹ := by
    rw [abs_inv, abs_mul, abs_of_pos (by positivity : 0 < 2 * K)]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left low (by positivity))
  have j : |-(2 * K * p₁ a) / (2 * K * p a) ^ 2| ≤ P / (2 * K * δ ^ 2) := by
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * K), abs_of_nonneg (sq_nonneg (2 * K * p a)), ← sq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * K)]
    calc 2 * K * |p₁ a| / (2 * K * |p a|) ^ 2 = |p₁ a| / (2 * K * |p a| ^ 2) := by field_simp
      _ ≤ P / (2 * K * δ ^ 2) := by gcongr
  rw [rippleS]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have d1 : ‖D a (y a)‖ ≤ c * Y := (D a).le_opNorm _ |>.trans (mul_le_mul hD hy (norm_nonneg _) c0)
  have d2 : ‖D₁ a (y a) + D a (y' a)‖ ≤ c₁ * Y + c * Y' := (norm_add_le _ _).trans (add_le_add ((D₁ a).le_opNorm _ |>.trans (mul_le_mul hD₁ hy (norm_nonneg _) c10)) ((D a).le_opNorm _ |>.trans (mul_le_mul hD hy' (norm_nonneg _) c0)))
  calc _ ≤ P / (2 * K * δ ^ 2) * (c * Y) + (2 * K * δ)⁻¹ * (c₁ * Y + c * Y') := add_le_add (mul_le_mul j d1 (norm_nonneg _) (by positivity)) (mul_le_mul i d2 (norm_nonneg _) (by positivity))
    _ = _ := by field_simp

/-- What goes into the bound: how large the passing and its slope are, how fast the phase turns at least, and how large the energy is. -/
structure Mild (σ p p₁ : ℝ → ℝ) (k D D₁ E : ℝ → W →L[ℂ] W) (α β δ m c c₁ P : ℝ) [CompleteSpace W] : Prop where
  δ0 : 0 < δ
  phase : ∀ a ∈ Icc α β, HasDerivAt σ (p a) a
  low : ∀ a ∈ Icc α β, δ ≤ |p a|
  dp : ∀ a ∈ Icc α β, HasDerivAt p (p₁ a) a
  hP : ∀ a ∈ Icc α β, |p₁ a| ≤ P
  self : ∀ a ∈ Icc α β, adjoint (k a) = k a
  hk : ∀ a ∈ Icc α β, ‖k a‖ ≤ m
  hD : ∀ a ∈ Icc α β, ‖D a‖ ≤ c
  hE : ∀ a ∈ Icc α β, ‖E a‖ ≤ c
  dD : ∀ a ∈ Icc α β, HasDerivAt D (D₁ a) a
  hD₁ : ∀ a ∈ Icc α β, ‖D₁ a‖ ≤ c₁

/-- The disturbance that is left, as a number. -/
noncomputable def rest (δ m c c₁ P : ℝ) : ℝ := m * (c / (2 * δ)) + P / (2 * δ ^ 2) * c + (c₁ + c * (m + c)) / (2 * δ)

/-- The number in the bound. It does not contain the large number `K`. -/
noncomputable def bound (T δ m c c₁ P : ℝ) : ℝ := 2 * (Real.exp 1 * ((c / (2 * δ)) ^ 2 + T ^ 2 * rest δ m c c₁ P ^ 2) + (c / (2 * δ)) ^ 2)

variable [CompleteSpace W]

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem sort_out (x v w d r : W) : -x + d - -v - (d + r) = -(x - v - w) + (-w - r) := by abel

/-- **Each of the two parts follows Schrödinger's equation.** What passes over from the other part turns quickly and averages out. The error is of the order `1 / K`, and the bound contains only the largest weight `N` of both parts together. Nothing else is asked of the two parts. -/
theorem near {K α β δ m c c₁ P N : ℝ} {σ p p₁ : ℝ → ℝ} {k D D₁ E : ℝ → W →L[ℂ] W} {x y v : ℝ → W} (K0 : 0 < K) (ab : α < β) (q : Mild σ p p₁ k D D₁ E α β δ m c c₁ P) (o : Pair K σ k D E α β x y)
    (hN : ∀ a ∈ Icc α β, weight x y a ≤ N) (start : v α = x α) (law : ∀ a ∈ Icc α β, HasDerivAt v (-(Complex.I • k a (v a))) a) {a : ℝ} (ha : a ∈ Icc α β) : ‖x a - v a‖ ^ 2 ≤ bound (β - α) δ m c c₁ P / K ^ 2 * N := by
  have δ0 := q.δ0
  have c0 : 0 ≤ c := (norm_nonneg _).trans (q.hD a ha)
  have m0 : 0 ≤ m := (norm_nonneg _).trans (q.hk a ha)
  have c10 : 0 ≤ c₁ := (norm_nonneg _).trans (q.hD₁ a ha)
  have P0 : 0 ≤ P := (abs_nonneg _).trans (q.hP a ha)
  have w0 : 0 ≤ N := le_trans (by unfold weight; positivity) (hN a ha)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = √N := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := hY ▸ Real.sqrt_nonneg _
  have Y2 : Y ^ 2 = N := by rw [hY, Real.sq_sqrt w0]
  have hx : ∀ s ∈ Icc α β, ‖x s‖ ≤ Y := fun s hs => by
    rw [hY]
    exact Real.le_sqrt_of_sq_le ((first_le x y s).trans (hN s hs))
  have hy : ∀ s ∈ Icc α β, ‖y s‖ ≤ Y := fun s hs => by
    rw [hY]
    exact Real.le_sqrt_of_sq_le ((second_le x y s).trans (hN s hs))
  obtain ⟨y', hy'⟩ : ∃ y' : ℝ → W, y' = fun s => Complex.I • k s (y s) + turn (K * (-(2 * σ s))) • E s (x s) := ⟨_, rfl⟩
  have by' : ∀ s ∈ Icc α β, ‖y' s‖ ≤ (m + c) * Y := fun s hs => by
    rw [hy', add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_I, one_mul]
      exact (k s).le_opNorm _ |>.trans (mul_le_mul (q.hk s hs) (hy s hs) (norm_nonneg _) m0)
    · rw [norm_smul, turn_norm, one_mul]
      exact (E s).le_opNorm _ |>.trans (mul_le_mul (q.hE s hs) (hx s hs) (norm_nonneg _) c0)
  obtain ⟨w, hw⟩ : ∃ w : ℝ → W, w = fun s => (-Complex.I) • turn (K * (2 * σ s)) • ripple K p D y s := ⟨_, rfl⟩
  have wn : ∀ s, ‖w s‖ = ‖ripple K p D y s‖ := fun s => by
    rw [hw]
    beta_reduce
    rw [smul_comm, norm_smul, turn_norm, one_mul, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have pn : ∀ s ∈ Icc α β, p s ≠ 0 := fun s hs => abs_pos.mp (δ0.trans_le (q.low s hs))
  have dw : ∀ s ∈ Icc α β, HasDerivAt w (turn (K * (2 * σ s)) • D s (y s) + turn (K * (2 * σ s)) • ((-Complex.I) • rippleS K p p₁ D D₁ y y' s)) s := fun s hs => by
    have dy : HasDerivAt y (y' s) s := by
      rw [hy']
      exact o.second s hs
    have u := (turned K0 (pn s hs) (q.phase s hs) (ripple_moves K0 (pn s hs) (q.dp s hs) (q.dD s hs) dy)).const_smul (-Complex.I)
    rw [hw]
    refine HasDerivAt.congr_deriv u ?_
    rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_comm (-Complex.I)]
  obtain ⟨A, hA⟩ : ∃ A, A = c / (2 * δ) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have wl : ∀ s ∈ Icc α β, ‖w s‖ ≤ A * Y / K := fun s hs => by
    rw [wn, hA]
    refine (ripple_le K0 δ0 (q.low s hs) (q.hD s hs) (hy s hs)).trans (le_of_eq ?_)
    field_simp
  obtain ⟨r, hr⟩ : ∃ r, r = rest δ m c c₁ P := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr, rest]; positivity
  have main := still ab q.self (f := fun s => x s - v s - w s) (R := fun s => -(Complex.I • k s (w s)) - turn (K * (2 * σ s)) • ((-Complex.I) • rippleS K p p₁ D D₁ y y' s)) (ρ := (r * Y / K) ^ 2) (fun s hs => by
      refine (((o.first s hs).sub (law s hs)).sub (dw s hs)).congr_deriv ?_
      rw [map_sub, map_sub, smul_sub, smul_sub]
      exact sort_out _ _ _ _ _) (fun s hs => by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have b1 : ‖-(Complex.I • k s (w s))‖ ≤ m * (A * Y / K) := by
        rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
        exact (k s).le_opNorm _ |>.trans (mul_le_mul (q.hk s hs) (wl s hs) (norm_nonneg _) m0)
      have b2 : ‖turn (K * (2 * σ s)) • ((-Complex.I) • rippleS K p p₁ D D₁ y y' s)‖ ≤ (P / (2 * δ ^ 2) * (c * Y) + (c₁ * Y + c * ((m + c) * Y)) / (2 * δ)) / K := by
        rw [norm_smul, turn_norm, one_mul, norm_smul, norm_neg, Complex.norm_I, one_mul]
        exact rippleS_le K0 δ0 (q.low s hs) (q.hP s hs) (q.hD s hs) (q.hD₁ s hs) (hy s hs) (by' s hs)
      refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
      rw [hr, hA, rest]
      field_simp
      ring) ha
  have s0 : x α - v α - w α = -w α := by rw [start, sub_self, zero_sub]
  beta_reduce at main
  rw [s0, norm_neg] at main
  have lα : α ∈ Icc α β := left_mem_Icc.mpr ab.le
  have q1 : ‖w α‖ ^ 2 ≤ (A * Y / K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (wl α lα) 2
  have q2 : ‖w a‖ ^ 2 ≤ (A * Y / K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (wl a ha) 2
  have t := two (a := x a - v a - w a) (b := w a)
  rw [sub_add_cancel] at t
  have e1 := Real.exp_pos 1
  have main' : ‖x a - v a - w a‖ ^ 2 ≤ Real.exp 1 * ((A * Y / K) ^ 2 + (β - α) ^ 2 * (r * Y / K) ^ 2) := main.trans (mul_le_mul_of_nonneg_left (by linarith) e1.le)
  calc ‖x a - v a‖ ^ 2 ≤ 2 * (Real.exp 1 * ((A * Y / K) ^ 2 + (β - α) ^ 2 * (r * Y / K) ^ 2) + (A * Y / K) ^ 2) := by linarith
    _ = 2 * (Real.exp 1 * (A ^ 2 + (β - α) ^ 2 * r ^ 2) + A ^ 2) / K ^ 2 * Y ^ 2 := by field_simp
    _ = _ := by
      rw [Y2, bound, hA, hr]

/-- **What one part is not given, it gets only to the order `1 / K`.** -/
theorem stays_empty {K α β δ m c c₁ P N : ℝ} {σ p p₁ : ℝ → ℝ} {k D D₁ E : ℝ → W →L[ℂ] W} {x y : ℝ → W} (K0 : 0 < K) (ab : α < β) (q : Mild σ p p₁ k D D₁ E α β δ m c c₁ P) (o : Pair K σ k D E α β x y)
    (hN : ∀ a ∈ Icc α β, weight x y a ≤ N) (empty : x α = 0) {a : ℝ} (ha : a ∈ Icc α β) : ‖x a‖ ^ 2 ≤ bound (β - α) δ m c c₁ P / K ^ 2 * N := by
  have n := near K0 ab q o hN (v := fun _ => 0) empty.symm (fun a _ => (hasDerivAt_const a (0 : W)).congr_deriv (by rw [map_zero, smul_zero, neg_zero])) ha
  rwa [sub_zero] at n

#print axioms ripple_moves
#print axioms turned
#print axioms ripple_le
#print axioms rippleS_le
#print axioms sort_out
#print axioms near
#print axioms stays_empty
end Branchtime
