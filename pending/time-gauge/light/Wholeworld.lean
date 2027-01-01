import Anyuniverse
import Openstates

/- **A closed universe with matter and infinitely many waves of light, and its own size as the clock.** The matter is anything with any law `R`. There are at most countably many waves of light. All of them act on the matter with their true strength, so they also act on each other through it. The masses act in proportion to the size of space. General relativity demands that the whole energy is zero (`Wholeworld`).

Such a universe is of the kind of `Anyuniverse` (`filled_lives`): its content is the matter and all waves together, and `Openlight.exists_moves` gives the law of this content. So in every solution the size tells a time in which the matter and all waves follow Schrödinger's equation together (`world_time`). `there_are` gives solutions of the equation of `Anyuniverse` for matter without light: the universes of `Sizeclock` are of this kind, and the mean square of their size is finite. Solutions with infinitely many waves that act on matter are found in `Filledstates.there_are`. -/
namespace Wholeworld
open ContinuousLinearMap Anyrest Anyuniverse Openfield Openlight Openclock Opentime Openstates Waveclocks Stored Truecounts Atomlight Blockforce
open OneTime (turn turn_norm turn_add)
open Wavedial (turn_zero)
open Sizelife (push levels Closed largest closed_still)
open scoped ComplexConjugate InnerProductSpace

section light
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The equation without time for a closed universe with matter and infinitely many waves of light.** `Φ n q` is the state of the matter that belongs to the level `n` of the size and to the pattern `q` of quanta in all waves. For every `n` and `q` these energies add up to zero: the energy of gravity, `- (p ^ 2 + a ^ 2) / 2`, the energy of the quanta, the energy of the matter, the energy between the matter and all waves, and the energy `μ a d` of the masses. The energy of the matter appears through its law `R`. -/
structure Universe (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (A : κ → W →L[ℂ] W) (μ : ℝ) (d : W →L[ℂ] W) (Φ : ℕ → Field κ W) : Prop where
  one : HasSum (fun n => ‖Φ n‖ ^ 2) 1
  zero : ∀ n q t, HasDerivAt (fun t => turn (energy f q * t) • (R t).symm (Φ n q)) (-Complex.I • turn (energy f q * t) • (R t).symm (acts A (Φ n) q + (μ : ℂ) • d (Sizedial.size Φ n q) - ((1 / 2 : ℂ) • (push (push Φ) n + Sizedial.size (Sizedial.size Φ) n)) q)) t

/-- The content of such a universe is the matter with all its light. -/
theorem filled_lives {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} (law_ : Goes R) {A : κ → W →L[ℂ] W} (hA : Summable fun k => ‖A k‖ ^ 2) {M : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (hM : Moves f R A M) {μ : ℝ} {d : W →L[ℂ] W} {Φ : ℕ → Field κ W} (u : Universe f R A μ d Φ) : Lives M μ (beside d) Φ where
  one := u.one
  zero n := by
    have k := from_patterns law_ hA hM (q := 0) (χ := Φ n) (η := (μ : ℂ) • beside d (Sizedial.size Φ n) - (1 / 2 : ℂ) • (push (push Φ) n + Sizedial.size (Sizedial.size Φ) n)) (fun q t => by
      have z := u.zero n q t
      simp only [add_zero]
      rw [at_sub, at_smul, beside_at, ← add_sub_assoc]
      exact z) 0
    have b : ∀ v, (M 0).symm v = v := fun v => by rw [undo hM.goes, neg_zero, hM.goes.start]
    have k' : HasDerivAt (fun t => turn (0 * t) • (M t).symm (Φ n)) (-Complex.I • turn (0 * 0) • (M 0).symm ((μ : ℂ) • beside d (Sizedial.size Φ n) - (1 / 2 : ℂ) • (push (push Φ) n + Sizedial.size (Sizedial.size Φ) n))) (-(0 : ℝ)) := by rwa [neg_zero]
    have m := k'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    refine (m.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · rw [b, zero_mul, turn_zero]
      module
    · show M t (Φ n) = turn (0 * -t) • (M (-t)).symm (Φ n)
      rw [undo hM.goes, neg_neg, zero_mul, turn_zero, one_smul]

/-- **The size of the universe tells the time of all matter and all light in it.** The matter is anything with any law `R`. There are at most countably many waves with any frequencies, and the squares of the strengths `‖A k‖` of their quanta have a finite sum. `Φ` is *any* solution of the equation without time, with a finite mean square of the size. Then the levels of the size can be cut into blocks such that for each block there is *one* story `χ i`.
* It obeys Schrödinger's equation for the matter and all waves in a universe with the size `√(2 start s L i) sin η`, at every pattern `q` of the quanta. This equation contains the energy of the quanta and of the matter, the full interaction of both, and the energy of the masses at this size.
* If the size shows the conformal time `hour b` since the big bang, the matter and the light are left in the state `χ i` at this time, up to the turning of its phase. The squares of all errors add up to at most `64 π ^ 2 ‖d‖ ^ 2 (G + l) l` with `l = μ / √2`.
* The changes of the content are at least the mean energy of the masses, up to an error that goes to zero as well.
Nothing is asked of the strength of the light. -/
theorem world_time {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} (law_ : Goes R) {A : κ → W →L[ℂ] W} (hA : Summable fun k => ‖A k‖ ^ 2) {μ : ℝ} (μ0 : 0 < μ) {d : W →L[ℂ] W} (sym : adjoint d = d) {Φ : ℕ → Field κ W} (u : Universe f R A μ d Φ) {T G : ℝ} (G0 : 0 < G) (mean : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖Φ n‖ ^ 2) T) (bound : (μ / √2) ^ 2 * T ≤ G ^ 2) :
    ∃ L s : ℕ, 2 ≤ L ∧ G / (μ / √2) ≤ L ∧ 0 < s ∧ s ≤ L ∧
      (∃ χ : ℕ → ℝ → Field κ W,
        (∀ i q η, HasDerivAt (fun η => turn (energy f q * η) • (R η).symm (χ i η q)) (-Complex.I • turn (energy f q * η) • (R η).symm (acts A (χ i η) q + ((μ * (√(2 * start s L i) * Real.sin η) : ℝ) : ℂ) • d (χ i η q))) η) ∧
        ∀ I, ∑ i ∈ Finset.range I, ∑ b ∈ Finset.Icc 1 (size s L i), ‖turn ((2 * Real.pi - hour (size s L i) b) / 2) • seen (start s L i) (size s L i) Φ b - χ i (hour (size s L i) b)‖ ^ 2 ≤ 64 * Real.pi ^ 2 * ‖d‖ ^ 2 * ((G + μ / √2) * (μ / √2))) ∧
      ∀ ε, 0 < ε → ∃ I₀, ∀ I, I₀ ≤ I → ‖∑' n, heavy μ (beside d) Φ n‖ ≤ alters s L μ (beside d) Φ I + √(32 * ‖d‖ ^ 2 * ((G + μ / √2) * (μ / √2))) + ε := by
  obtain ⟨M, hM⟩ := exists_moves (f := f) law_ hA
  obtain ⟨L, s, L2, many, s0, sL, ⟨χ, sol, near⟩, moves⟩ := every_universe hM.goes μ0 (by rw [beside_star, sym]) (filled_lives law_ hA hM u) G0 mean bound
  have less : ‖beside (κ := κ) d‖ ^ 2 ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg (beside (κ := κ) d)) (beside_norm d) 2
  have l0 : 0 < μ / √2 := by positivity
  have z : 0 ≤ (G + μ / √2) * (μ / √2) := by positivity
  refine ⟨L, s, L2, many, s0, sL, ⟨χ, fun i q η => ?_, fun I => (near I).trans ?_⟩, fun ε ε0 => ?_⟩
  · have k := in_patterns hM (sol i) q η
    simpa only [at_smul, beside_at] using k
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left less (by positivity)) z
  · obtain ⟨I₀, h⟩ := moves ε ε0
    have root := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left less (by norm_num : (0 : ℝ) ≤ 32)) z)
    exact ⟨I₀, fun I hI => (h I hI).trans (by linarith)⟩

end light

section matter
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
/-- **The universes of `Sizelife` are of this kind.** There the matter has a bounded energy `h`, and a constant `R` of radiation is added. Here both together are the content. -/
theorem closed_lives {R μ : ℝ} {h d : W →L[ℂ] W} {φ : ℕ → W} (c : Closed R μ h d φ) {V : ℝ → W ≃ₗᵢ[ℂ] W} (gen : ∀ w, HasDerivAt (fun η => V η w) (-Complex.I • (h w + (R : ℂ) • w)) 0) : Lives V μ d φ where
  one := c.one
  zero n := by
    refine (gen (φ n)).congr_deriv ?_
    have z := c.zero n
    congr 1
    rw [← sub_eq_zero, ← z]
    abel

/-- **The theorems speak about something.** The matter has finitely many independent states, and the sign of the mass has no meaning for it (`Sizeclock.Mirror`). Choose any number `M > 0` for the largest size in units of the Compton wavelength and an error `δ`. Then for every small enough mass `μ` there is a closed universe of the kind of `Anyuniverse` with this largest size, up to `δ`. The bound `G` in `Anyuniverse.every_universe` can be the same for all these masses. So its error goes to zero with `μ`. -/
theorem there_are [FiniteDimensional ℂ W] [Nontrivial W] {S h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (mirror : Sizeclock.Mirror S h d) {M δ : ℝ} (M0 : 0 < M) (δ0 : 0 < δ) :
    ∃ μ₀ G : ℝ, 0 < μ₀ ∧ 0 < G ∧ ∀ μ, 0 < μ → μ ≤ μ₀ → ∃ (R : ℝ) (V : ℝ → W ≃ₗᵢ[ℂ] W) (φ : ℕ → W) (T : ℝ), Goes V ∧ Lives V μ d φ ∧ |μ * largest R - M| ≤ δ ∧ HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖φ n‖ ^ 2) T ∧ (μ / √2) ^ 2 * T ≤ G ^ 2 := by
  obtain ⟨μ₁, μ10, all⟩ := Sizeclock.there_are self sym mirror M0 (lt_min δ0 (half_pos M0))
  set B := (M + δ) ^ 2 / 4 + 1 / 2 with hB
  have B0 : 0 < B := by positivity
  set K := 9 * ((‖-h‖ + 1 + ‖d‖ * √B) / 1) ^ 2 with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨min μ₁ 1, √(B * K + 1), lt_min μ10 one_pos, Real.sqrt_pos.mpr (by positivity), fun μ μ0 le => ?_⟩
  obtain ⟨R, s, φ, _, c, _, big⟩ := all μ μ0 (le.trans (min_le_left _ _))
  have μ1 := le.trans (min_le_right _ _)
  have small := big.trans (min_le_left _ _)
  have half := (abs_le.mp (big.trans (min_le_right _ _))).1
  have l0 : 0 < largest R := pos_of_mul_pos_right (by linarith : 0 < μ * largest R) μ0.le
  have E0 : 0 < R - 1 / 2 := by
    have := Real.sqrt_pos.mp l0
    linarith
  have sq : largest R ^ 2 = 2 * (R - 1 / 2) := Real.sq_sqrt (by linarith)
  have two : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have lB : (μ / √2) ^ 2 * ((R - 1 / 2) / 1 + 1) ≤ B := by
    have up := pow_le_pow_left₀ (by positivity) (by linarith [(abs_le.mp small).2] : μ * largest R ≤ M + δ) 2
    rw [mul_pow, sq] at up
    have one := pow_le_pow_left₀ μ0.le μ1 2
    rw [div_pow, two, div_one, hB]
    linarith
  have hG : ‖((μ * (√2)⁻¹ : ℝ) : ℂ) • -d‖ * √((R - 1 / 2) / 1 + 1) ≤ ‖d‖ * √B := by
    have p : 0 < μ / √2 := by positivity
    rw [← div_eq_mul_inv, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg p.le]
    have : μ / √2 * √((R - 1 / 2) / 1 + 1) ≤ √B := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact lB)
    have := mul_le_mul_of_nonneg_left this (norm_nonneg d)
    linarith
  obtain ⟨ms, mb⟩ := near_mean ((closed_still sym).mp c) one_pos E0.le le_rfl hG
  have self' : adjoint (h + (R : ℂ) • (1 : W →L[ℂ] W)) = h + (R : ℂ) • (1 : W →L[ℂ] W) := by
    rw [map_add, self, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal]
    congr 2
    exact adjoint_id
  obtain ⟨U, cont, group, hU⟩ := Atomintime.has_law self'
  have law : Goes U := ⟨fun w => (U 0).injective (by rw [← group, add_zero]), group, cont⟩
  have gen : ∀ w, HasDerivAt (fun η => U η w) (-Complex.I • (h w + (R : ℂ) • w)) 0 := fun w => by
    have k := hU w (-0)
    have m := k.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    refine (m.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · rw [undo law, neg_neg, law.start, neg_one_smul, neg_smul]
      rfl
    · show U t w = (U (-t)).symm w
      rw [undo law, neg_neg]
  refine ⟨R, U, φ, _, law, closed_lives c gen, small, ms.hasSum, ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  calc (μ / √2) ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) * ‖φ n‖ ^ 2 ≤ (μ / √2) ^ 2 * (((R - 1 / 2) / 1 + 1) * K) := mul_le_mul_of_nonneg_left mb (sq_nonneg _)
    _ = (μ / √2) ^ 2 * ((R - 1 / 2) / 1 + 1) * K := by ring
    _ ≤ B * K := mul_le_mul_of_nonneg_right lB K0
    _ ≤ B * K + 1 := by linarith

end matter

#print axioms filled_lives
#print axioms world_time
#print axioms closed_lives
#print axioms there_are
end Wholeworld
