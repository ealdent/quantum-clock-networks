import Anycontent
import Onestory

/- **In every state of a universe that is stretched differently in its three directions, bodies age by the time of relativity.**

**The setting.** Space is the same at every place, but not in every direction. It has a mean size `a` and two numbers `x` and `y` that say how unevenly it is stretched. The three lengths are `a exp (x + √3 y)`, `a exp (x - √3 y)` and `a exp (-2 x)`, as Misner wrote them. This is the universe of Bianchi's type I. The equation without time has second slopes in all three numbers. The momenta of `x` and `y` never change. A state is a sum of waves in `x` and `y`, and for each wave, with the momenta `K b` and `K c`, what is left is an equation with one size. In it `(b² + c²) / a²` is added to the right side of Friedmann's equation (`uneven`, `three_sizes`).

**What is proved.** `Ψ` is any solution with finitely many waves in `x` and `y` and with a body at rest. For each wave the body has its own age `τ i` at the mean size `a`, in the expanding and in the contracting part, up to an error of the order `1 / K` (`uneven_space`). This age is the one of relativity: as a function of it the mean size follows Einstein's equation for such a space (`relativity_uneven`), and the stretching goes on as relativity says (`drift`). At the same mean size a body is younger if space was stretched unevenly (`younger`).

What this does not show. Questions about the stretching itself can show that the state is a sum over the momenta. Only questions about the body find a mixture. Light has to press equally in all directions, as it does while it is scattered all the time. Light that flies freely does not, and then the momenta of `x` and `y` change. `uneven_space` starts from the equations for each wave. That these follow from the equation with three sizes, because different waves cannot cancel, is not proved here. -/
namespace Threesizes
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Twohistories Everyuniverse Everyage Amounts Anycontent Topology

/-- The right side of Friedmann's equation if space is stretched differently in its three directions. The number `s` says how strongly. -/
noncomputable def uneven (r m e s a : ℝ) : ℝ := friedmann r m 0 e a + s * (a ^ 2)⁻¹
/-- The number `p` in the equation with one size, for a space that is stretched unevenly. -/
noncomputable def pace (r m e s a : ℝ) : ℝ := √(uneven r m e s a)

/-- The slope of `uneven`. -/
theorem uneven_moves (r m e s : ℝ) {a : ℝ} (a0 : 0 < a) : HasDerivAt (uneven r m e s) (fried₁ m 0 e a + s * (-(2 * a) / (a ^ 2) ^ 2)) a := by
  have sq : HasDerivAt (fun a : ℝ => a ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
  exact (fried_moves r m 0 e a).add ((sq.inv (by positivity)).const_mul s)

/-- The second slope of `uneven`. -/
theorem uneven₁_moves (m e s : ℝ) {a : ℝ} (a0 : 0 < a) : HasDerivAt (fun a => fried₁ m 0 e a + s * (-(2 * a) / (a ^ 2) ^ 2)) (fried₂ 0 e a + s * (6 / a ^ 4)) a := by
  have sq : HasDerivAt (fun a : ℝ => (a ^ 2) ^ 2) (4 * a ^ 3) a := by
    have := (hasDerivAt_pow 4 a)
    refine (this.congr_deriv (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by ring)
  have n : HasDerivAt (fun a : ℝ => -(2 * a)) (-2) a := by simpa using ((hasDerivAt_id a).const_mul 2).neg
  refine ((fried₁_moves m 0 e a).add ((n.div sq (by positivity)).const_mul s)).congr_deriv ?_
  congr 2
  field_simp
  ring

/-- With matter and without negative parts the universe never stops. -/
theorem uneven_pos {r m e s : ℝ} (r0 : 0 ≤ r) (m0 : 0 < m) (e0 : 0 ≤ e) (s0 : 0 ≤ s) {a : ℝ} (a0 : 0 < a) : 0 < uneven r m e s a := by
  have := always r0 m0 le_rfl e0 a0 (k := 0)
  unfold uneven
  positivity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable {J : Type*} [Fintype J] {K : ℝ} {b c : J → ℝ}

/-- A sum of waves in the two numbers `x` and `y` that say how unevenly space is stretched. The momenta are `K b i` and `K c i`, the strengths `z i`, and `ψ i` is the content that belongs to each wave. -/
noncomputable def spread (K : ℝ) (b c : J → ℝ) (z : J → ℂ) (ψ : J → ℝ → W) (x y a : ℝ) : W := ∑ i, (z i * turn (K * (b i * x + c i * y))) • ψ i a

/-- The slope of a sum. -/
theorem all_slopes {F : J → ℝ → W} {F' : J → W} {u : ℝ} (d : ∀ i, HasDerivAt (F i) (F' i) u) : HasDerivAt (fun u => ∑ i, F i u) (∑ i, F' i) u := by
  refine (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => d i).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  rw [Finset.sum_apply]

/-- The slope of the sum of waves in the size. -/
theorem along_a {z : J → ℂ} {ψ g : J → ℝ → W} {x y a : ℝ} (d : ∀ i, HasDerivAt (ψ i) (g i a) a) : HasDerivAt (spread K b c z ψ x y) (spread K b c z g x y a) a :=
  all_slopes fun i => (d i).const_smul _

/-- The slope of a turning number. -/
theorem turn_along {θ : ℝ → ℝ} {q u : ℝ} (d : HasDerivAt θ q u) : HasDerivAt (fun u => turn (θ u)) (Complex.I * (q : ℂ) * turn (θ u)) u := by
  have base : HasDerivAt turn (Complex.I * turn (θ u)) (θ u) := by
    have := Anyroom.turn_moves 1 (θ u)
    simpa using this
  refine (HasDerivAt.scomp u base d).congr_deriv ?_
  rw [← Complex.coe_smul, smul_eq_mul]
  ring

/-- The slope in `x`. -/
theorem along_x {z : J → ℂ} {ψ : J → ℝ → W} {x y a : ℝ} : HasDerivAt (fun x => spread K b c z ψ x y a) (spread K b c (fun i => z i * (Complex.I * (K * b i : ℝ))) ψ x y a) x :=
  all_slopes fun i => by
    have d : HasDerivAt (fun x : ℝ => K * (b i * x + c i * y)) (K * b i) x := by simpa using (((hasDerivAt_id x).const_mul (b i)).add_const (c i * y)).const_mul K
    refine (((turn_along d).const_mul (z i)).smul_const (ψ i a)).congr_deriv ?_
    congr 1
    ring

/-- The slope in `y`. -/
theorem along_y {z : J → ℂ} {ψ : J → ℝ → W} {x y a : ℝ} : HasDerivAt (fun y => spread K b c z ψ x y a) (spread K b c (fun i => z i * (Complex.I * (K * c i : ℝ))) ψ x y a) y :=
  all_slopes fun i => by
    have d : HasDerivAt (fun y : ℝ => K * (b i * x + c i * y)) (K * c i) y := by simpa using (((hasDerivAt_id y).const_mul (c i)).const_add (b i * x)).const_mul K
    refine (((turn_along d).const_mul (z i)).smul_const (ψ i a)).congr_deriv ?_
    congr 1
    ring

/-- One wave of the sum obeys the equation with three sizes. -/
theorem one_wave {r m e a B C : ℝ} (up : 0 < uneven r m e (B ^ 2 + C ^ 2) a) (t : ℂ) (u v : W) :
    (1 * t) • (-((K ^ 2 * pace r m e (B ^ 2 + C ^ 2) a ^ 2 : ℝ) • u + (2 * K : ℝ) • v)) = -((K ^ 2 * friedmann r m 0 e a : ℝ) • ((1 * t) • u) + (2 * K : ℝ) • ((1 * t) • v)) + ((a ^ 2)⁻¹ : ℝ) • ((1 * (Complex.I * (K * B : ℝ)) * (Complex.I * (K * B : ℝ)) * t) • u + (1 * (Complex.I * (K * C : ℝ)) * (Complex.I * (K * C : ℝ)) * t) • u) := by
  rw [pace, Real.sq_sqrt up.le, uneven]
  generalize (a ^ 2)⁻¹ = q
  generalize friedmann r m 0 e a = F
  simp only [← Complex.coe_smul]
  match_scalars
  · linear_combination (-(t * q * (K * B) ^ 2 + t * q * (K * C) ^ 2)) * Complex.I_sq
  · ring

/-- **The equation without time for three sizes of space.** A state is a sum of waves in the two numbers `x` and `y` that say how unevenly space is stretched. If the content `ψ i` of each wave obeys the equation with one size and with its own `p`, the whole state obeys the equation of Wheeler and DeWitt for three sizes. Its second slope in `a` is given by Friedmann's equation, by the energy of the content, and by `1 / a²` times the second slopes in `x` and `y`. -/
theorem three_sizes {r m e α β : ℝ} {h : ℝ → W →L[ℂ] W} {ψ g : J → ℝ → W} (up : ∀ i, ∀ a ∈ Icc α β, 0 < uneven r m e (b i ^ 2 + c i ^ 2) a) (o : ∀ i, Timeless K (pace r m e (b i ^ 2 + c i ^ 2)) h α β (ψ i) (g i)) :
    ∃ Ψa Ψaa Ψx Ψxx Ψy Ψyy : ℝ → ℝ → ℝ → W, ∀ a ∈ Icc α β, ∀ x y,
      HasDerivAt (fun a => spread K b c 1 ψ x y a) (Ψa x y a) a ∧ HasDerivAt (fun a => Ψa x y a) (Ψaa x y a) a ∧
      HasDerivAt (fun x => spread K b c 1 ψ x y a) (Ψx x y a) x ∧ HasDerivAt (fun x => Ψx x y a) (Ψxx x y a) x ∧
      HasDerivAt (fun y => spread K b c 1 ψ x y a) (Ψy x y a) y ∧ HasDerivAt (fun y => Ψy x y a) (Ψyy x y a) y ∧
      Ψaa x y a = -((K ^ 2 * friedmann r m 0 e a : ℝ) • spread K b c 1 ψ x y a + (2 * K : ℝ) • h a (spread K b c 1 ψ x y a)) + ((a ^ 2)⁻¹ : ℝ) • (Ψxx x y a + Ψyy x y a) := by
  refine ⟨spread K b c 1 g, spread K b c 1 fun i a => -((K ^ 2 * pace r m e (b i ^ 2 + c i ^ 2) a ^ 2 : ℝ) • ψ i a + (2 * K : ℝ) • h a (ψ i a)), _, _, _, _, fun a ha x y =>
    ⟨along_a fun i => (o i).slope a ha, along_a fun i => (o i).law a ha, along_x, along_x, along_y, along_y, ?_⟩⟩
  simp only [spread, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Pi.one_apply]
  exact Finset.sum_congr rfl fun i _ => one_wave (up i a ha) _ _ _

/-- **The bodies show the time of relativity.** Let `s` be the mean size as a function of the time `τ` of a body at rest. Then the square of its rate of expansion is the one that Einstein's equations give for a space that is stretched unevenly. The last term falls like one over the sixth power of the size. -/
theorem relativity_uneven {r m e q t s' : ℝ} {τ s : ℝ → ℝ} (s0 : 0 < s t) (up : 0 < uneven r m e q (s t)) (dτ : HasDerivAt τ (s t / pace r m e q (s t)) (s t)) (inverse : ∀ᶠ u in 𝓝 t, τ (s u) = u) (ds : HasDerivAt s s' t) :
    (s' / s t) ^ 2 = r / s t ^ 4 + m / s t ^ 3 + e + q / s t ^ 6 := by
  have p0 : 0 < pace r m e q (s t) := Real.sqrt_pos.mpr up
  have c := (dτ.comp t ds).unique ((hasDerivAt_id t).congr_of_eventuallyEq inverse)
  have e1 : s' = pace r m e q (s t) / s t := by
    field_simp at c ⊢
    linarith
  rw [e1, div_div, div_pow, pace, Real.sq_sqrt up.le, uneven, friedmann]
  field_simp
  ring

/-- **The stretching goes on as relativity says.** The phase of a wave with the momentum `K B` changes with `B` by this amount in one step of the size. So a sum of such waves has its place in `x` where `x` grows by `B / (a² p)` in one step of the size. In the time of a body at rest this is `B / a³`. -/
theorem drift {r m e C a B : ℝ} (up : 0 < uneven r m e (B ^ 2 + C ^ 2) a) : HasDerivAt (fun B => pace r m e (B ^ 2 + C ^ 2) a) (B / (a ^ 2 * pace r m e (B ^ 2 + C ^ 2) a)) B := by
  have d : HasDerivAt (fun B : ℝ => uneven r m e (B ^ 2 + C ^ 2) a) (2 * B * (a ^ 2)⁻¹) B := by
    have := (((hasDerivAt_pow 2 B).add_const (C ^ 2)).mul_const (a ^ 2)⁻¹).const_add (friedmann r m 0 e a)
    exact this.congr_deriv (by norm_num)
  refine (d.sqrt up.ne').congr_deriv ?_
  rw [pace, mul_assoc, mul_div_mul_left _ _ two_ne_zero, ← div_eq_mul_inv, div_div]

/-- **A body is younger if space was stretched unevenly.** At the same mean size it has a smaller age. -/
theorem younger {r m e s s' α β : ℝ} (ab : α < β) (α0 : 0 < α) (pos : ∀ a ∈ Icc α β, 0 < uneven r m e s a) (more : s < s') : ∫ a in α..β, a / pace r m e s' a < ∫ a in α..β, a / pace r m e s a := by
  have a0 : ∀ a ∈ Icc α β, 0 < a := fun a ha => α0.trans_le ha.1
  have sp : ∀ a ∈ Icc α β, 0 < pace r m e s a := fun a ha => Real.sqrt_pos.mpr (pos a ha)
  have lt : ∀ a ∈ Icc α β, pace r m e s a < pace r m e s' a := fun a ha => Real.sqrt_lt_sqrt (pos a ha).le (by
    have := mul_lt_mul_of_pos_right more (inv_pos.mpr (pow_pos (a0 a ha) 2))
    unfold uneven
    linarith)
  have c : ∀ s, ContinuousOn (pace r m e s) (Icc α β) := fun s => Real.continuous_sqrt.comp_continuousOn fun a ha => (uneven_moves r m e s (a0 a ha)).continuousAt.continuousWithinAt
  have sm : ∀ a ∈ Icc α β, a / pace r m e s' a < a / pace r m e s a := fun a ha => div_lt_div_of_pos_left (a0 a ha) (sp a ha) (lt a ha)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ab (continuousOn_id.div (c s') fun a ha => ((sp a ha).trans (lt a ha)).ne') (continuousOn_id.div (c s) fun a ha => (sp a ha).ne')
    (fun a ha => (sm a (Ioc_subset_Icc_self ha)).le) ⟨β, right_mem_Icc.mpr ab.le, sm β (right_mem_Icc.mpr ab.le)⟩

variable [CompleteSpace W] {I : Type*} [Fintype I] [DecidableEq I] {Q : I → W →L[ℂ] W} {r m e α β : ℝ} {b c : I → ℝ} {H : W →L[ℂ] W}

/-- Two solutions of Schrödinger's equation with the same start are the same. -/
theorem same_start {k : ℝ → W →L[ℂ] W} (self : ∀ a ∈ Icc α β, adjoint (k a) = k a) {v u : ℝ → W} (dv : ∀ a ∈ Icc α β, HasDerivAt v (-(Complex.I • k a (v a))) a) (du : ∀ a ∈ Icc α β, HasDerivAt u (-(Complex.I • k a (u a))) a) (start : v α = u α) {a : ℝ} (ha : a ∈ Icc α β) : v a = u a := by
  have := same_norm self (v := v - u) (fun a ha => ((dv a ha).sub (du a ha)).congr_deriv (by rw [Pi.sub_apply, map_sub, smul_sub]; abel)) ha
  rw [Pi.sub_apply, Pi.sub_apply, start, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this
  exact this

/-- **In every state of a space that is stretched unevenly, a body ages by the time of relativity.** The state is a sum over waves `i` in `x` and `y`, each with its own momenta `K b i` and `K c i` (`Wide`). For each of them there is an age `τ i`, and the body is in the state `φ i (τ i a)` in the expanding part and `χ i (-τ i a)` in the contracting part. Both follow Schrödinger's equation. The errors and the mixture are those of `Timely`. -/
theorem uneven_space (ab : α < β) (α0 : 0 < α) (pos : ∀ i, ∀ a ∈ Icc α β, 0 < uneven r m e (b i ^ 2 + c i ^ 2) a) (s : Sorted Q) (sH : adjoint H = H) (qH : ∀ i x, Q i (H x) = H (Q i x))
    {f f₁ : ℝ → ℝ} (df : ∀ a ∈ Icc α β, HasDerivAt f (f₁ a) a) (cf : ContinuousOn f₁ (Icc α β)) :
    ∃ σ τ : I → ℝ → ℝ, (∀ i, σ i α = 0 ∧ τ i α = 0) ∧ (∀ i, ∀ a ∈ Icc α β, HasDerivAt (σ i) (pace r m e (b i ^ 2 + c i ^ 2) a) a ∧ HasDerivAt (τ i) (a / pace r m e (b i ^ 2 + c i ^ 2) a) a) ∧
      ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ G : ℝ → W, Wide K (fun i => pace r m e (b i ^ 2 + c i ^ 2)) Q (filled H 0) α β Ψ G →
        ∃ φ χ : I → ℝ → W, (∀ i t, HasDerivAt (φ i) (-(Complex.I • H (φ i t))) t) ∧ (∀ i t, HasDerivAt (χ i) (-(Complex.I • H (χ i t))) t) ∧
          ∃ v w : I → ℝ → W, (∀ i, ∀ a ∈ Icc α β, v i a = φ i (τ i a) ∧ w i a = χ i (-τ i a)) ∧ Timely K C (fun i => pace r m e (b i ^ 2 + c i ^ 2)) σ Q (filled H 0) f α β Ψ G v w := by
  have at0 : ∀ a ∈ Icc α β, 0 < a := fun a ha => α0.trans_le ha.1
  have cu₂ : ∀ i, ContinuousOn (fun a => fried₂ 0 e a + (b i ^ 2 + c i ^ 2) * (6 / a ^ 4)) (Icc α β) := fun i => by
    unfold fried₂
    exact (by fun_prop : Continuous fun a : ℝ => 2 * (0 : ℝ) + 12 * e * a ^ 2).continuousOn.add (continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun a ha => by have := at0 a ha; positivity))
  choose p₁ p₂ dp dp₁ cp₂ using fun i => root (pos i) (fun a ha => uneven_moves r m e (b i ^ 2 + c i ^ 2) (at0 a ha)) (fun a ha => uneven₁_moves m e (b i ^ 2 + c i ^ 2) (at0 a ha)) (cu₂ i)
  have pp : ∀ i, ∀ a ∈ Icc α β, 0 < pace r m e (b i ^ 2 + c i ^ 2) a := fun i a ha => Real.sqrt_pos.mpr (pos i a ha)
  have cp : ∀ i, ContinuousOn (pace r m e (b i ^ 2 + c i ^ 2)) (Icc α β) := fun i a ha => (dp i a ha).continuousAt.continuousWithinAt
  have s0 : adjoint (0 : W →L[ℂ] W) = 0 := map_zero _
  obtain ⟨σ, σ0, dσ, C, K₀, K00, main⟩ := any_content ab pp dp dp₁ cp₂ (fun a _ => filled_self sH s0 a) (fun a _ => (by
    have := ((hasDerivAt_id a).smul_const H).add_const (0 : W →L[ℂ] W)
    rwa [one_smul] at this : HasDerivAt (filled H 0) H a)) continuousOn_const s (fun i a _ x => by
      rw [filled, add_zero, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, qH]) df cf
  choose τ τ0 dτ using fun i => road ab.le (g := fun a => a / pace r m e (b i ^ 2 + c i ^ 2) a) (continuousOn_id.div (cp i) fun a ha => (pp i a ha).ne')
  choose η η0 dη using fun i => road ab.le (g := fun a => 1 / pace r m e (b i ^ 2 + c i ^ 2) a) ((continuousOn_const (c := (1 : ℝ))).div (cp i) fun a ha => (pp i a ha).ne')
  refine ⟨σ, τ, fun i => ⟨σ0 i, τ0 i⟩, fun i a ha => ⟨dσ i a ha, dτ i a ha⟩, C, K₀, K00, fun K hK Ψ G o => ?_⟩
  obtain ⟨v, w, t⟩ := main K hK Ψ G o
  have sol : ∀ x : W, ∃ φ : ℝ → W, φ 0 = x ∧ ∀ t, HasDerivAt φ (-(Complex.I • H (φ t))) t := fun x =>
    Solve.exists_start (A := fun _ => (-(Complex.I • H) : W →L[ℂ] W).restrictScalars ℝ) (fun _ => continuous_const) x
  choose φ φ0 hφ using fun i => sol (v i α)
  choose χ χ0 hχ using fun i => sol (w i α)
  have ps : ∀ i, ∀ a ∈ Icc α β, adjoint (pull (pace r m e (b i ^ 2 + c i ^ 2)) (filled H 0) a) = pull (pace r m e (b i ^ 2 + c i ^ 2)) (filled H 0) a := fun i a _ => by
    rw [pull, ← Complex.coe_smul, map_smulₛₗ, filled_self sH s0, Complex.conj_ofReal]
  refine ⟨φ, χ, hφ, hχ, v, w, fun i a ha => ⟨?_, ?_⟩, t⟩
  · exact same_start (ps i) (t.law_up i) (fun a ha => story_moves (Onestory.alone (hφ i)) (dτ i a ha) (dη i a ha)) (by rw [τ0, φ0]) ha
  · refine same_start (k := fun a => -pull (pace r m e (b i ^ 2 + c i ^ 2)) (filled H 0) a) (u := fun a => χ i (-τ i a)) (fun a ha => by rw [map_neg, ps i a ha]) (fun a ha => (t.law_down i a ha).congr_deriv (by rw [ContinuousLinearMap.neg_apply, smul_neg, neg_neg])) (fun a ha => ?_) (by show w i α = χ i (-τ i α); rw [τ0, neg_zero, χ0]) ha
    refine (HasDerivAt.scomp a (hχ i (-τ i a)) (dτ i a ha).neg).congr_deriv ?_
    change _ = -(Complex.I • (-pull (pace r m e (b i ^ 2 + c i ^ 2)) (filled H 0) a) (χ i (-τ i a)))
    rw [pull, filled, ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, add_zero]
    simp only [← Complex.coe_smul, smul_neg, smul_smul, neg_smul, neg_neg]
    match_scalars
    ring

#print axioms uneven_moves
#print axioms uneven₁_moves
#print axioms uneven_pos
#print axioms all_slopes
#print axioms along_a
#print axioms turn_along
#print axioms along_x
#print axioms along_y
#print axioms one_wave
#print axioms three_sizes
#print axioms relativity_uneven
#print axioms drift
#print axioms younger
#print axioms same_start
#print axioms uneven_space
end Threesizes
