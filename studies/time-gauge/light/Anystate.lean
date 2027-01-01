import Lightkept
import Digital

/- **Nothing here needs a state that is exactly unchanging.** The division into histories works for every state of light and matter, also for a state that changes (`moving_any`). The histories then show together at each time what the state shows at this time, and the light in them is as strong as in the state at this time. If the state hardly changes during the time `T` (`Hardly`), this is what it shows at the start, up to a small error (`moving_hardly`). So the energy of the state has to be sharp only so far that the state stays nearly the same during the time that one looks at. The proofs are those of `Nearlykept`, `Glowkept` and `Lightkept`, with the state at the time `t` in place of the state at the start. -/
namespace Anystate
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Atomlight Truecounts Strength Truelight Nearlykept Populated Howstrong Lightkept

section abstract
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} {A : Type*} [Fintype A] {L : ℕ}
  {U₀ U U₁ U₂ : ℝ → V ≃ₗᵢ[ℂ] V} {b v r m : ι → V →L[ℂ] V} {ω ω' : ι → ℝ} {η κ G : ℝ} {s : Finset ι} {Φ : V} {q : A → V →L[ℂ] V}

/-- `Strong.matter_near` for any state. At the time `t` the histories show what the state shows at this time. -/
theorem matter_any [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) (hL : L ≠ 0) {T : ℝ} (T0 : 0 ≤ T)
    (whole : ∀ i x, r i x = adjoint (b i) (b i (r i x))) {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ) (window : ∀ a, ∀ i ∈ s, ∀ x, ‖r i (q a x) - (ρ a i : ℂ) • q a x‖ ≤ σ * ‖q a x‖)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (0 + 2 * (L * η + κ)))) (hy : y = 2 / √L + κ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ Shown b s L q Φ χ ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ x, ‖b i (U t (χ x)) - (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖r i (U t (χ x)) - (ρ x.2 i : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → (∀ a, B * q a = q a * B) → ‖∑ x, ⟪U t (χ x), B (U t (χ x))⟫_ℂ - ⟪U t Φ, B (U t Φ)⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ M : J × A → ℝ → V ≃ₗᵢ[ℂ] V, (∀ x, Evolves U₀ (M x) (drive v ω s fun i => ρ x.2 i * w x.1 i)) → ∑ x, ‖U t (χ x) - M x t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  obtain ⟨J, i, χ, w, w1, sum, more, all⟩ := h.mixed_near hq k0 n0 one hL le_rfl T0 (fun t _ _ i _ => by rw [← whole i (U t Φ), sub_self, norm_zero]) ρ1 s0 (fun t _ _ i hi Y hY => by
    refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (window a i hi (Y (U t Φ))) 2).trans_eq ?_
    simp only [mul_pow]
    rw [← Finset.mul_sum, hq.parts, same_len (word_whole h.keeps hY), LinearIsometryEquiv.norm_map, one, one_pow, mul_one]) hG hν hy hz
  refine ⟨J, i, χ, w, w1, sum, more, fun t t0 tT => ?_⟩
  obtain ⟨-, a, c, d, -, e⟩ := all t t0 tT
  exact ⟨a, c, d, e⟩

/-- **The light in the histories acts as strongly as in the state, at every time**, for any state. Matter that acts on the waves by the operators `m i` is given. Its interaction with the waves makes of the histories at the time `t` something of the same size as of the state at the time `t`. -/
theorem later_any [DecidableEq ι] {J : Type} [Fintype J] {χ : J × A → V} (sh : Shown b s L q Φ χ) (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (h' : Strong U₁ U₂ b m r ω' η s) (hq' : Sorts U₁ b m r s q κ) (one : ‖Φ‖ = 1) (k0 : 0 ≤ κ) (n0 : 0 ≤ η)
    (whole : ∀ i x, r i x = adjoint (b i) (b i (r i x))) (hG : ∑ i ∈ s, ‖m i‖ ≤ G) {T ν : ℝ} (hν : T * ((∑ i ∈ s, ‖v i‖) * (0 + 2 * (L * η + κ))) ≤ ν) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    |∑ x, ‖pull b m r s (U t (χ x))‖ ^ 2 - ‖pull b m r s (U t Φ)‖ ^ 2| ≤ 2 * (2 * G) * (2 * G * ν + (G * (2 * κ) + G * (2 * (L * η)))) := by
  have G0 : 0 ≤ G := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hG
  have C0 : 0 ≤ 2 * G := by positivity
  have ν0 : 0 ≤ ν := le_trans (mul_nonneg (t0.trans tT) (by positivity)) hν
  have size := Glowkept.pull_size h' hG
  have bound : ∀ u, ‖pull b m r s u‖ ≤ 2 * G * ‖u‖ := fun u => ((pull b m r s).le_opNorm u).trans (mul_le_mul_of_nonneg_right size (norm_nonneg _))
  let X : V →L[ℂ] V := pull b m r s * ((U t).toContinuousLinearEquiv : V →L[ℂ] V)
  have hX : ∀ u, X u = pull b m r s (U t u) := fun _ => rfl
  have k := sh X X ((‖pull b m r s (U t Φ)‖ ^ 2 : ℝ) : ℂ) (2 * (2 * G) * (2 * G * ν + (G * (2 * κ) + G * (2 * (L * η))))) fun Y hY => by
    have iso := word_whole h.keeps hY
    have y1 : ‖Y Φ‖ = 1 := (same_len iso Φ).trans one
    obtain ⟨τ, τ1, hτ⟩ := h.returns hq k0 n0 one le_rfl (fun t _ _ i _ => by rw [← whole i (U t Φ), sub_self, norm_zero]) hν hY t0 tT
    have o1 : ‖U t Φ‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans one
    have y2 : ‖Y (U t Φ)‖ = 1 := (same_len iso _).trans o1
    have same : ∀ a, ‖pull b m r s (τ • q a (Y (U t Φ)))‖ = ‖pull b m r s (q a (Y (U t Φ)))‖ := fun a => by
      simp only [map_smul, norm_smul, τ1, one_mul]
    have s1 : ∑ a, ‖pull b m r s (U t (q a (Y Φ)))‖ ^ 2 ≤ (2 * G) ^ 2 := by
      refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (bound _) 2).trans_eq ?_
      simp only [mul_pow, LinearIsometryEquiv.norm_map]
      rw [← Finset.mul_sum, hq.parts, y1, one_pow, mul_one]
    have s2 : ∑ a, ‖pull b m r s (τ • q a (Y (U t Φ)))‖ ^ 2 ≤ (2 * G) ^ 2 := by
      simp only [same]
      refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (bound _) 2).trans_eq ?_
      simp only [mul_pow]
      rw [← Finset.mul_sum, hq.parts, y2, one_pow, mul_one]
    have s3 : ∑ a, ‖pull b m r s (U t (q a (Y Φ))) - pull b m r s (τ • q a (Y (U t Φ)))‖ ^ 2 ≤ (2 * G * ν) ^ 2 := by
      refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (?_ : _ ≤ 2 * G * ‖U t (q a (Y Φ)) - τ • q a (Y (U t Φ))‖) 2).trans ?_
      · rw [← map_sub]; exact bound _
      · simp only [mul_pow]
        rw [← Finset.mul_sum, ← mul_pow]
        exact mul_le_mul_of_nonneg_left hτ (sq_nonneg _)
    have t1 := sizes_near C0 (by positivity) s1 s2 s3
    simp only [same] at t1
    have t2 := Glowkept.asked h' hq' o1 k0 n0 whole hG hY
    have e : ∑ a, ⟪X (q a (Y Φ)), X (q a (Y Φ))⟫_ℂ - ((‖pull b m r s (U t Φ)‖ ^ 2 : ℝ) : ℂ) = ((∑ a, ‖pull b m r s (U t (q a (Y Φ)))‖ ^ 2 - ‖pull b m r s (U t Φ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_sum]
      simp only [sq_inner, hX]
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_sub_le _ (∑ a, ‖pull b m r s (q a (Y (U t Φ)))‖ ^ 2) _).trans ?_
    linarith
  have e : ∑ x, ⟪X (χ x), X (χ x)⟫_ℂ - ((‖pull b m r s (U t Φ)‖ ^ 2 : ℝ) : ℂ) = ((∑ x, ‖pull b m r s (U t (χ x))‖ ^ 2 - ‖pull b m r s (U t Φ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sum]
    simp only [sq_inner, hX]
  rwa [e, Complex.norm_real, Real.norm_eq_abs] at k

end abstract

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- `Lightkept.glow_kept` for any state. -/
theorem glow_any [DecidableEq κ] {A : Type} [Fintype A] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {L : ℕ} {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) {θ : A → (κ →₀ ℕ) → ℝ} {γ : ℝ} (c0 : 0 ≤ γ) (h1 : ∀ a n, |θ a n| ≤ 1) (unity : ∀ n, ∑ a, θ a n ^ 2 = 1) (step : ∀ k ∈ s, ∀ n, ∑ a, (θ a (n + Finsupp.single k 1) - θ a n) ^ 2 ≤ γ ^ 2) {Φ : Field κ W} (one : ‖Φ‖ = 1)
    {G ν : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hν : ν = T * (G * (2 * (L * η + γ)))) {J : Type} [Fintype J] {χ : J × A → Field κ W} (sh : Shown (hand (W := W)) s L (fun a => shade (θ a) (h1 a)) Φ χ) {M : κ → W →L[ℂ] W} (hM : ∑ k ∈ s, ‖M k‖ ≤ G) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    |∑ x, ‖glow M N s (U t (χ x))‖ ^ 2 - ‖glow M N s (U t Φ)‖ ^ 2| ≤ 2 * (2 * G) * (2 * G * ν + (G * (2 * γ) + G * (2 * (L * η)))) := by
  obtain ⟨U₂, hU₂, -, -⟩ := Lawstands.true_law (f := f) (R := fun _ => LinearIsometryEquiv.refl ℂ W) (fun _ => continuous_const) M N s
  have a := (Finset.sum_le_sum fun k (_ : k ∈ s) => beside_norm (κ := κ) (g k)).trans hG
  have b := (Finset.sum_le_sum fun k (_ : k ∈ s) => beside_norm (κ := κ) (M k)).trans hM
  rw [glow_pull]
  refine later_any sh (true_strong g N s hη hU) (sorts_light g N s θ h1 unity step) (true_strong M N s hη hU₂) (sorts_light M N s θ h1 unity step) one c0 n0 (fun k x => dim_whole k (N k) x) b ?_ t0 tT
  rw [hν, zero_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (by positivity)) (t0.trans tT)

/-- `Lightkept.true_kept` for any state. What is compared with the state at the time `t` is compared with the state at this time. -/
theorem true_any [DecidableEq κ] {A : Type} [Fintype A] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1)
    {L : ℕ} (hL : L ≠ 0) {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T) (θ : A → (κ →₀ ℕ) → ℝ) (unity : ∀ n, ∑ a, θ a n ^ 2 = 1) {γ : ℝ} (c0 : 0 ≤ γ) (step : ∀ k ∈ s, ∀ n, ∑ a, (θ a (n + Finsupp.single k 1) - θ a n) ^ 2 ≤ γ ^ 2)
    {ρ : A → κ → ℝ} (ρ1 : ∀ a k, |ρ a k| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ) (win : ∀ a, ∀ k ∈ s, ∀ n, θ a n ≠ 0 → |root (N k) (n k) - ρ a k| ≤ σ)
    {G ν y z : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hν : ν = T * (G * (2 * (L * η + γ)))) (hy : y = 2 / √L + γ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ (∀ k ∈ s, |∑ j, ρ j.2 k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ z + L * η) ∧ (∀ k ∈ s, |∑ j, ρ j.2 k ^ 2 * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) (dim k (N k) Φ)⟫_ℂ).re| ≤ 2 * (z + L * η)) ∧ (∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ x, ‖felt M N S (χ x)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ 2 * G * (G * γ + G * (L * η))) ∧ (∀ t, 0 ≤ t → t ≤ T → ∀ M : κ → W →L[ℂ] W, ∑ k ∈ s, ‖M k‖ ≤ G → |∑ x, ‖glow M N s (U t (χ x))‖ ^ 2 - ‖glow M N s (U t Φ)‖ ^ 2| ≤ 2 * (2 * G) * (2 * G * ν + (G * (2 * γ) + G * (2 * (L * η))))) ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ x, ‖hand k (U t (χ x)) - (w x.1 k * turn (-f k * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ k ∈ s, ∑ x, ‖dim k (N k) (U t (χ x)) - (ρ x.2 k : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : W →L[ℂ] W, ‖∑ x, ⟪U t (χ x), beside B (U t (χ x))⟫_ℂ - ⟪U t Φ, beside B (U t Φ)⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ m : J × A → ℝ → W ≃ₗᵢ[ℂ] W, (∀ x, Evolves R (m x) (drive g (fun k => -f k) s fun k => ρ x.2 k * w x.1 k)) → ∑ x, ‖U t (χ x) - law f (m x) t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have h1 : ∀ a n, |θ a n| ≤ 1 := fun a n => abs_le_of_unity (unity n) a
  have G0 : 0 ≤ G := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hG
  have ν0 : 0 ≤ ν := by rw [hν]; positivity
  have hS := true_strong (f := f) (R := R) g N s hη hU
  have hQ := sorts_light (f := f) (R := R) g N s θ h1 unity step
  obtain ⟨J, i, χ, w, w1, sum, more, all⟩ := matter_any hS hQ c0 n0 one hL T0 (fun k x => dim_whole k (N k) x) ρ1 s0 (fun a k hk x => shade_window (θ a) (h1 a) k (N k) (win a k hk) x) ((Finset.sum_le_sum fun k _ => beside_norm _).trans hG) (hν.trans (by ring)) hy hz
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have near : ∀ k ∈ s, ∑ x, ‖dim k (N k) (χ x) - (ρ x.2 k : ℂ) • χ x‖ ^ 2 ≤ z ^ 2 := fun k hk => by
    have a := (all 0 le_rfl T0).2.1 k hk
    have e : ∀ x, ‖dim k (N k) (U 0 (χ x)) - (ρ x.2 k : ℂ) • U 0 (χ x)‖ = ‖dim k (N k) (χ x) - (ρ x.2 k : ℂ) • χ x‖ := fun x => by
      rw [hU.start, show dim k (N k) (law f R 0 (χ x)) = law f R 0 (dim k (N k) (χ x)) from weigh_law 0 (χ x), ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
    simpa only [e] using a
  have slow : ∀ k ∈ s, ∀ Y, Word (fun i => adjoint (hand (W := W) i)) L s Y → ‖Y * dim k (N k) - dim k (N k) * Y‖ ≤ L * η := fun k hk Y hY =>
    word_slow (c := fun i => adjoint (hand (W := W) i)) (i := k) hS.short (hS.gentle k hk) (fun l lk => hS.foreign k l (Ne.symm lk)) (word_more hY)
  have com : ∀ k a, dim k (N k) * shade (W := W) (θ a) (h1 a) = shade (θ a) (h1 a) * dim k (N k) := fun k a => (hQ.strength a k).symm
  have com' : ∀ k a, dim k (N k) * dim k (N k) * shade (W := W) (θ a) (h1 a) = shade (θ a) (h1 a) * (dim k (N k) * dim k (N k)) := fun k a => by
    rw [mul_assoc, com k a, ← mul_assoc, com k a, mul_assoc]
  refine ⟨J, i, χ, w, w1, sum, fun k hk => ?_, fun k hk => ?_, fun S hSs M hM => ?_, fun t t0 tT M hM => ?_, fun t t0 tT => ?_⟩
  · exact mean_near sum (dim k (N k)) (ρ := fun x => ρ x.2 k) z0 (near k hk) (more.near hS hQ one _ _ (com k) (slow k hk))
  · have a := mean_twice sum (hS.capped k) (ρ := fun x => ρ x.2 k) (fun x => ρ1 x.2 k) z0 (near k hk) (more.near hS hQ one _ _ (com' k) fun Y hY => slow_twice (hS.capped k) (slow k hk Y hY))
    rw [← mul_add] at a
    exact a
  · refine more.felt hS hQ one n0 c0 (fun k x => dim_whole k (N k) x) hSs (m := fun k => beside (M k)) (fun k l => ?_) (fun k a => ?_) ((Finset.sum_le_sum fun k _ => beside_norm _).trans hM)
    · rw [hand_take]; exact (beside_put _ _).eq
    · exact (weigh_beside _).symm
  · exact glow_any g N s hU hη n0 c0 h1 unity step one hG hν more hM t0 tT
  obtain ⟨a, c, d, e⟩ := all t t0 tT
  refine ⟨a, c, fun B => ?_, fun m hm => e (fun x => law f (m x)) fun x => ?_⟩
  · exact (d (beside B) (fun k _ => by rw [hand_take]; exact (beside_put _ _).eq) fun a => (weigh_beside B).symm).trans (mul_le_mul_of_nonneg_left (beside_norm B) (by positivity))
  · have := carry (f := f) (hm x) (fun t => drive_le g _ s (fun k => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, w1, mul_one]; exact ρ1 x.2 k) t) fun t => by rw [beside_star, (hm x).sym]
    simpa only [beside_drive] using this

/-- `Lightkept.any_kept` for any state. -/
theorem any_any [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1)
    {L : ℕ} (hL : L ≠ 0) {m : ℕ} (hm : m ≠ 0) {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T)
    {G γ ν y z : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hγ : γ = √(2 * m * η)) (hν : ν = T * (G * (2 * (L * η + γ)))) (hy : y = 2 / √L + γ + 2 * ν) (hz : z = 1 / m + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), (∀ j k, ‖w j k‖ = 1) ∧ (∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ (∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ z + L * η) ∧ (∀ k ∈ s, |∑ j, ρ j k ^ 2 * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) (dim k (N k) Φ)⟫_ℂ).re| ≤ 2 * (z + L * η)) ∧ (∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ x, ‖felt M N S (χ x)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ 2 * G * (G * γ + G * (L * η))) ∧ (∀ t, 0 ≤ t → t ≤ T → ∀ M : κ → W →L[ℂ] W, ∑ k ∈ s, ‖M k‖ ≤ G → |∑ x, ‖glow M N s (U t (χ x))‖ ^ 2 - ‖glow M N s (U t Φ)‖ ^ 2| ≤ 2 * (2 * G) * (2 * G * ν + (G * (2 * γ) + G * (2 * (L * η))))) ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ - ⟪U t Φ, beside B (U t Φ)⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (μ j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have γ0 : 0 ≤ γ := by rw [hγ]; exact Real.sqrt_nonneg _
  have γ2 : γ ^ 2 = 2 * m * η := by rw [hγ, Real.sq_sqrt (by positivity)]
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := true_any (A := Fin s.card → Fin (m + 1)) g N s hU one hL hη n0 T0 (pane N s m) (pane_unity N s m) γ0 (fun k hk n => (pane_step N s m hk n).trans (by rw [γ2]; exact mul_le_mul_of_nonneg_left (hη k hk) (by positivity))) (ρ := level s m) (fun a k => abs_le.mpr ⟨by linarith [(level_bounds s m a k).1], (level_bounds s m a k).2⟩) (σ := 1 / m) (by positivity) (fun a k hk n h => pane_win N s m hm a hk n h) hG hν hy hz
  exact ⟨J × (Fin s.card → Fin (m + 1)), inferInstance, χ, fun x => w x.1, fun x => level s m x.2, fun x k => w1 x.1 k, fun x k => level_bounds s m x.2 k, sum, all⟩

/-- **The histories go with the state `Φ`, whether it changes or not.** The conditions `phases`, `strengths`, `chances`, `goes`, `keeps` and `obeys` are those of `Populated.Moving`.

* `shows`: at every time `t` up to `T` the histories show together what the state shows at this time, for all quantities of the matter and of other things.
* `mean`, `square`: at the start the strength of each wave, and its square, have the same means in the histories as in `Φ`.
* `felt`, `lights`: the light acts as strongly on any matter in the histories as in the state, at the start and at the time `t`. -/
structure Follows (G : ℝ) (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W) (T ε : ℝ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) : Prop where
  phases : ∀ j k, ‖w j k‖ = 1
  strengths : ∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1
  chances : ∑ j, ‖χ j‖ ^ 2 = 1
  goes : ∀ t, 0 ≤ t → t ≤ T → ∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  keeps : ∀ t, 0 ≤ t → t ≤ T → ∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  shows : ∀ t, 0 ≤ t → t ≤ T → ∀ B : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ - ⟪U t Φ, beside B (U t Φ)⟫_ℂ‖ ≤ ε * ‖B‖
  obeys : ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2
  mean : ∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ ε
  square : ∀ k ∈ s, |∑ j, ρ j k ^ 2 * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) (dim k (N k) Φ)⟫_ℂ).re| ≤ ε
  felt : ∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ j, ‖Howstrong.felt M N S (χ j)‖ ^ 2 - ‖Howstrong.felt M N S Φ‖ ^ 2| ≤ ε
  lights : ∀ t, 0 ≤ t → t ≤ T → ∀ M : κ → W →L[ℂ] W, ∑ k ∈ s, ‖M k‖ ≤ G → |∑ j, ‖glow M N s (U t (χ j))‖ ^ 2 - ‖glow M N s (U t Φ)‖ ^ 2| ≤ ε

/-- **Every state is a mixture of histories in moving light, whether it changes or not.** The number `N₀` depends only on `T`, `G` and `ε`. It does not depend on the waves or on the state. -/
theorem moving_any {T G ε : ℝ} (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ N₀ : ℕ, ∀ {κ : Type*} [Countable κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W),
    (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ k ∈ s, N₀ ≤ N k) → ∑ k ∈ s, ‖g k‖ ≤ G →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Follows G f R U g N s Φ T ε χ w ρ := by
  have G1 : 0 ≤ G + 1 := by linarith
  obtain ⟨e, e4, he, hG', hG2⟩ := share_error G0 e0
  obtain ⟨L, m, N₀, hL, hm, h0, b1, b2, b3, b4⟩ := errors_small (T := T + 1) G1 e4
  refine ⟨N₀, fun {κ _ _ W _ _ _} f R U g N s Φ hU one big hG => ?_⟩
  have p0 : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hη : ∀ k ∈ s, √(1 / (N k : ℝ)) ≤ √(1 / (N₀ : ℝ)) := fun k hk =>
    Real.sqrt_le_sqrt (one_div_le_one_div_of_le p0 (by exact_mod_cast big k hk))
  have both : (G + 1) * (2 * ((L : ℝ) * √(1 / (N₀ : ℝ)) + √(2 * m * √(1 / (N₀ : ℝ))))) ≤ e := by
    have x0 : 0 ≤ (L : ℝ) * √(1 / (N₀ : ℝ)) := by positivity
    have y0 : 0 ≤ √(2 * m * √(1 / (N₀ : ℝ))) := Real.sqrt_nonneg _
    generalize (L : ℝ) * √(1 / (N₀ : ℝ)) = x at *
    generalize √(2 * m * √(1 / (N₀ : ℝ))) = y at *
    have c : (G + 1) * (2 * (x + y)) ≤ (T + 1) * ((G + 1) * (2 * (x + y))) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have small : (L : ℝ) * √(1 / (N₀ : ℝ)) ≤ e := by
    have x0 : 0 ≤ (L : ℝ) * √(1 / (N₀ : ℝ)) := by positivity
    have y0 : 0 ≤ √(2 * m * √(1 / (N₀ : ℝ))) := Real.sqrt_nonneg _
    generalize (L : ℝ) * √(1 / (N₀ : ℝ)) = x at *
    generalize √(2 * m * √(1 / (N₀ : ℝ))) = y at *
    have a : 2 * (x + y) ≤ (G + 1) * (2 * (x + y)) := le_mul_of_one_le_left (by positivity) (by linarith)
    have c : (G + 1) * (2 * (x + y)) ≤ (T + 1) * ((G + 1) * (2 * (x + y))) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  obtain ⟨J, i, χ, w, ρ, w1, ρ1, sum, h1, h2, h3, h4, all⟩ := any_any g N s hU one hL hm hη (Real.sqrt_nonneg _) (T := T + 1) (by linarith) (G := G + 1) (by linarith) rfl rfl rfl rfl
  have k := mul_le_mul_of_nonneg_left both G1
  exact ⟨J, i, χ, w, ρ, w1, ρ1, sum,
    fun t t0 tT k hk => ((all t t0 (by linarith)).1 k hk).trans (pow_le_pow_left₀ (by positivity) (b1.trans (by linarith)) 2),
    fun t t0 tT k hk => ((all t t0 (by linarith)).2.1 k hk).trans (pow_le_pow_left₀ (by positivity) (b2.trans (by linarith)) 2),
    fun t t0 tT B => ((all t t0 (by linarith)).2.2.1 B).trans (mul_le_mul_of_nonneg_right (b3.trans (by linarith)) (norm_nonneg _)),
    fun t t0 tT μ hμ => ((all t t0 (by linarith)).2.2.2 μ hμ).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (b4.trans (by linarith)) t0) 2),
    fun k hk => (h1 k hk).trans (by linarith), fun k hk => (h2 k hk).trans (by linarith), fun S hS M' hM => (h3 S hS M' (hM.trans (by linarith))).trans (by linarith),
    fun t t0 tT M' hM => (h4 t t0 (by linarith) M' (hM.trans (by linarith))).trans (last_error G1 hG2 both b3 (by linarith) e4.le)⟩

/-- **A state that hardly changes.** During the time `T` the state stays the same up to a phase and up to `r`. A state whose energy is sharp up to a small part of one over `T` is of this kind. -/
def Hardly (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (Φ : Field κ W) (T r : ℝ) : Prop := ∀ t, 0 ≤ t → t ≤ T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U t Φ - p • Φ‖ ≤ r

omit [Countable κ] [CompleteSpace W] in
theorem never_hardly {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (T : ℝ) {r : ℝ} (r0 : 0 ≤ r) : Hardly U Φ T r := fun t _ _ => by
  obtain ⟨p, hp⟩ := rest t
  refine ⟨p, ?_, by rw [hp, sub_self, norm_zero]; exact r0⟩
  have := congrArg norm hp
  rwa [LinearIsometryEquiv.norm_map, norm_smul, one, mul_one, eq_comm] at this

omit [Countable κ] [CompleteSpace W] in
/-- **A state with a nearly sharp energy hardly changes.** The state is a sum of parts with sharp energies, and all these energies are within `w` of one energy `e`. Then the state stays the same during the time `T`, up to a phase and up to `w * T`. -/
theorem narrow_hardly {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {J : Type*} [Fintype J] {φ : J → Field κ W} {E : J → ℝ} (apart : ∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0) (sharp : ∀ j t, U t (φ j) = turn (-E j * t) • φ j) (one : ‖∑ j, φ j‖ = 1)
    {e w : ℝ} (w0 : 0 ≤ w) (near : ∀ j, |E j - e| ≤ w) (T : ℝ) : Hardly U (∑ j, φ j) T (w * T) := fun t t0 tT => by
  classical
  have own : ∀ x : Field κ W, ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have squares : ∀ c : J → ℂ, ‖∑ j, c j • φ j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 * ‖φ j‖ ^ 2 := fun c => by
    have k : ⟪∑ j, c j • φ j, ∑ j, c j • φ j⟫_ℂ = ((∑ j, ‖c j‖ ^ 2 * ‖φ j‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ ne => by rw [inner_smul_left, inner_smul_right, apart i j ne.symm, mul_zero, mul_zero]) (fun h => absurd (Finset.mem_univ i) h),
        own, norm_smul, mul_pow]
    exact Complex.ofReal_injective ((own _).symm.trans k)
  have whole : ∑ j, ‖φ j‖ ^ 2 = 1 := by
    have := squares fun _ => 1
    simpa [one] using this.symm
  refine ⟨turn (-e * t), turn_norm _, abs_le_of_sq_le_sq' ?_ (mul_nonneg w0 (t0.trans tT)) |>.2⟩
  have split : U t (∑ j, φ j) - turn (-e * t) • ∑ j, φ j = ∑ j, (turn (-E j * t) - turn (-e * t)) • φ j := by
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [sharp, sub_smul]
  rw [split, squares, ← mul_one ((w * T) ^ 2), ← whole, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((Digital.turn_near _ _).trans ?_) 2) (sq_nonneg _)
  rw [show -E j * t - -e * t = -(E j - e) * t by ring, abs_mul, abs_neg, abs_of_nonneg t0]
  exact mul_le_mul (near j) tT t0 w0

/-- **Every state that hardly changes is a mixture of histories in moving light, and these histories show at every time what the state shows at the start.** This is `Lightkept.moving_kept` without the condition that the state never changes. The state may change by `r` during the time `T`, where `r > 0` depends only on `G` and `ε`. -/
theorem moving_hardly {G ε : ℝ} (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ∀ T : ℝ, 0 ≤ T → ∃ N₀ : ℕ, ∀ {κ : Type*} [Countable κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W),
    (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → Hardly U Φ T r → (∀ k ∈ s, N₀ ≤ N k) → ∑ k ∈ s, ‖g k‖ ≤ G →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f R U g N s Φ T ε χ w ρ ∧
      (∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ ε) ∧
      (∀ k ∈ s, |∑ j, ρ j k ^ 2 * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) (dim k (N k) Φ)⟫_ℂ).re| ≤ ε) ∧
      (∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ j, ‖felt M N S (χ j)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ ε) ∧
      ∀ t, 0 ≤ t → t ≤ T → ∀ M : κ → W →L[ℂ] W, ∑ k ∈ s, ‖M k‖ ≤ G → |∑ j, ‖glow M N s (U t (χ j))‖ ^ 2 - ‖glow M N s Φ‖ ^ 2| ≤ ε := by
  set r := ε / (4 + 16 * G ^ 2) with hr
  have p : 0 < 4 + 16 * G ^ 2 := by positivity
  have r0 : 0 < r := div_pos e0 p
  have k : (4 + 16 * G ^ 2) * r = ε := by rw [hr]; field_simp
  have G2 := mul_nonneg (sq_nonneg G) r0.le
  refine ⟨r, r0, fun T T0 => ?_⟩
  obtain ⟨N₀, there⟩ := moving_any T0 G0 (half_pos e0)
  refine ⟨N₀, fun {κ _ _ W _ _ _} f R U g N s Φ hU one still big hG => ?_⟩
  obtain ⟨J, i, χ, w, ρ, F⟩ := there f R U g N s Φ hU one big hG
  have near : ∀ t, 0 ≤ t → t ≤ T → ∀ B : W →L[ℂ] W, ‖⟪U t Φ, beside B (U t Φ)⟫_ℂ - ⟪Φ, beside B Φ⟫_ℂ‖ ≤ 2 * r * ‖B‖ := fun t t0 tT B => by
    obtain ⟨p, p1, hp⟩ := still t t0 tT
    have e : ⟪p • Φ, beside B (p • Φ)⟫_ℂ = ⟪Φ, beside B Φ⟫_ℂ := by
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, p1]
      simp
    have f : ⟪U t Φ, beside B (U t Φ)⟫_ℂ - ⟪p • Φ, beside B (p • Φ)⟫_ℂ = ⟪U t Φ - p • Φ, beside B (U t Φ)⟫_ℂ + ⟪p • Φ, beside B (U t Φ - p • Φ)⟫_ℂ := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    have b : ∀ x : Field κ W, ‖beside (κ := κ) B x‖ ≤ ‖B‖ * ‖x‖ := fun x => ((beside (κ := κ) B).le_opNorm x).trans (mul_le_mul_of_nonneg_right (beside_norm B) (norm_nonneg _))
    rw [← e, f]
    refine (norm_add_le _ _).trans ?_
    have b1 := (norm_inner_le_norm (𝕜 := ℂ) (U t Φ - p • Φ) (beside B (U t Φ))).trans (mul_le_mul hp (b (U t Φ)) (norm_nonneg _) r0.le)
    have b2 := (norm_inner_le_norm (𝕜 := ℂ) (p • Φ) (beside B (U t Φ - p • Φ))).trans (mul_le_mul_of_nonneg_left ((b _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg B))) (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map, one] at b1
    rw [norm_smul, p1, one] at b2
    linarith
  refine ⟨J, i, χ, w, ρ, ⟨F.phases, F.strengths, F.chances, fun t t0 tT k hk => (F.goes t t0 tT k hk).trans (pow_le_pow_left₀ (half_pos e0).le (by linarith) 2), fun t t0 tT k hk => (F.keeps t t0 tT k hk).trans (pow_le_pow_left₀ (half_pos e0).le (by linarith) 2), fun t t0 tT B => ?_, fun t t0 tT m hm => (F.obeys t t0 tT m hm).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) t0) 2)⟩, fun k hk => (F.mean k hk).trans (by linarith), fun k hk => (F.square k hk).trans (by linarith), fun S hS M hM => (F.felt S hS M hM).trans (by linarith), fun t t0 tT M hM => ?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (F.shows t t0 tT B) (near t t0 tT B)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · obtain ⟨p, p1, hp⟩ := still t t0 tT
    have size : ‖glow (W := W) M N s‖ ≤ 2 * G := by
      obtain ⟨U₂, hU₂, -, -⟩ := Lawstands.true_law (f := f) (R := fun _ => LinearIsometryEquiv.refl ℂ W) (fun _ => continuous_const) M N s
      rw [glow_pull]
      exact Glowkept.pull_size (true_strong M N s (η := ∑ k ∈ s, √(1 / (N k : ℝ))) (fun k hk => Finset.single_le_sum (f := fun k => √(1 / (N k : ℝ))) (fun _ _ => Real.sqrt_nonneg _) hk) hU₂) ((Finset.sum_le_sum fun k (_ : k ∈ s) => beside_norm (κ := κ) (M k)).trans hM)
    have b : ∀ x : Field κ W, ‖glow M N s x‖ ≤ 2 * G * ‖x‖ := fun x => ((glow M N s).le_opNorm x).trans (mul_le_mul_of_nonneg_right size (norm_nonneg _))
    have n1 : ‖glow M N s (U t Φ)‖ ≤ 2 * G := (b _).trans_eq (by rw [LinearIsometryEquiv.norm_map, one, mul_one])
    have n2 : ‖glow M N s (p • Φ)‖ ≤ 2 * G := (b _).trans_eq (by rw [norm_smul, p1, one, mul_one, mul_one])
    have n3 : ‖glow M N s (U t Φ) - glow M N s (p • Φ)‖ ≤ 2 * G * r := by
      rw [← map_sub]
      exact (b _).trans (mul_le_mul_of_nonneg_left hp (by positivity))
    have q := Glowkept.squares_near n1 n2 n3
    rw [map_smul, norm_smul, p1, one_mul] at q
    refine (abs_sub_le _ (‖glow M N s (U t Φ)‖ ^ 2) _).trans ((add_le_add (F.lights t t0 tT M hM) q).trans ?_)
    nlinarith

#print axioms matter_any
#print axioms later_any
#print axioms glow_any
#print axioms true_any
#print axioms any_any
#print axioms moving_any
#print axioms never_hardly
#print axioms narrow_hardly
#print axioms moving_hardly
end Anystate
