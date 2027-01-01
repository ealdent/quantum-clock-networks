import Manystates
import Dustroad
import Onestory

/- **Each place in the universe has its own time, and it is the one of relativity.**

The setting is the one of `Manysizes`. Each place `i` has its own light `r i`, matter `m i` and curvature `k i`, so each place expands in its own way. A dense place expands differently from an empty one. At each place there is a body at rest with the inner energy `H i`.

**What is proved** (`own_times`). Take any state that obeys all equations without time, one for each place. There is a content `Φ (t 1, …, t N)` that depends on one time for each place and follows Schrödinger's equation in each of them. The part of the state in which the places expand or contract as `w` says, at the sizes `a i`, is `Φ` at the times `± τ i (a i)`. Here `τ i` is the time of relativity at the place `i`, from Friedmann's equation with the matter of this place. The error is at most `∏ (1 + C i / K i) - 1`.

So a state without time does not contain one time for all of space. It contains the time of each place, and it does not say which moments at two places belong together. Relativity says something weaker: of two moments that a signal can connect, one is the earlier. Here no signal passes, so no two moments have an order.

What this does not show. See `Manysizes`. The places do not act on each other, so nothing can carry a message from one clock to another. -/
namespace Owntimes
open scoped InnerProductSpace
open Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Twohistories Everyuniverse Everyage Anycontent Manysizes Manystates Topology Function

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The story of a body passes through everything that has nothing to do with its energy. -/
theorem passes_all {H B : W →L[ℂ] W} (sH : adjoint H = H) (com : B * H = H * B) {U : ℝ → W →L[ℂ] W} (U0 : U 0 = ContinuousLinearMap.id ℂ W) (d : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) (t : ℝ) : B * U t = U t * B := by
  have app : ∀ (F : ℝ → W →L[ℂ] W) (F' : W →L[ℂ] W) (t : ℝ) (x : W), HasDerivAt F F' t → HasDerivAt (fun t => F t x) (F' x) t := fun F F' t x d => Smoothstory.through ((ContinuousLinearMap.apply ℂ W x).restrictScalars ℝ) d
  ext x
  have law : ∀ s, HasDerivAt (fun s => B (U s x) - U s (B x)) (-(Complex.I • H (B (U s x) - U s (B x)))) s := fun s => by
    refine ((Smoothstory.through (B.restrictScalars ℝ) (app _ _ s x (d s))).sub (app _ _ s (B x) (d s))).congr_deriv ?_
    have c : B (H (U s x)) = H (B (U s x)) := congrArg (fun F : W →L[ℂ] W => F (U s x)) com
    show B (-(Complex.I • H (U s x))) - -(Complex.I • H (U s (B x))) = _
    rw [map_neg, map_smul, c, map_sub, smul_sub]
    abel
  have zero : ‖B (U t x) - U t (B x)‖ = ‖B (U 0 x) - U 0 (B x)‖ := by
    rcases le_total 0 t with h | h
    · exact same_norm (k := fun _ => H) (α := 0) (β := t) (fun _ _ => sH) (v := fun s => B (U s x) - U s (B x)) (fun s _ => law s) (right_mem_Icc.mpr h)
    · exact (same_norm (k := fun _ => H) (α := t) (β := 0) (fun _ _ => sH) (v := fun s => B (U s x) - U s (B x)) (fun s _ => law s) (right_mem_Icc.mpr h)).symm
  rw [U0, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at zero
  exact zero

/-- **A content that lives in many times.** Each place `i` has a body with the inner energy `H i` and its own time. For every start at the time zero of all places there is one content for all choices of the times, and it follows Schrödinger's equation in each of them. -/
theorem many_lives {H : ι → W →L[ℂ] W} (sH : ∀ i, adjoint (H i) = H i) (com : ∀ i j, i ≠ j → H i * H j = H j * H i) (x : W) :
    ∃ Φ : (ι → ℝ) → W, Φ 0 = x ∧ ∀ i t, HasDerivAt (fun s => Φ (update t i s)) (-(Complex.I • H i (Φ t))) (t i) := by
  choose U U0 dU using fun i => Dustroad.life_is (H i)
  have L := Finset.nodup_toList (Finset.univ : Finset ι)
  have mem : ∀ i, i ∈ (Finset.univ : Finset ι).toList := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  refine ⟨fun t => ((Finset.univ : Finset ι).toList.map fun j => U j (t j)).prod x, ?_, fun i t => ?_⟩
  · have : ((Finset.univ : Finset ι).toList.map fun j => U j ((0 : ι → ℝ) j)).prod = 1 := List.prod_eq_one fun y hy => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact U0 j
    show ((Finset.univ : Finset ι).toList.map fun j => U j ((0 : ι → ℝ) j)).prod x = x
    rw [this, ContinuousLinearMap.one_apply]
  · have d : HasDerivAt (U i) ((-(Complex.I • H i)) * U i (t i)) (t i) := (dU i (t i)).congr_deriv (by rw [neg_mul, smul_mul_assoc]; rfl)
    have := list_moves U t d _ L (mem i)
    rw [pull_out (fun j => U j (t j)) (fun j ne => ?_) _ L (mem i)] at this
    · exact Smoothstory.through ((ContinuousLinearMap.apply ℂ W x).restrictScalars ℝ) this
    · refine passes_all (sH j) ?_ (U0 j) (dU j) (t j)
      rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, com i j ne.symm]

variable {r m k : ι → ℝ} {e : ℝ} {α β : ι → ℝ} {H : ι → W →L[ℂ] W}

/-- **Each place has its own time, and it is the one of relativity.** `X` is any state that obeys one equation without time for each place `i`. `Φ w` is a content in many times that follows Schrödinger's equation in each of them. In the part of the state in which the places with `w i = true` expand and the other ones contract, the body at the place `i` has the age `τ i (a i)` or `-τ i (a i)`, where `τ i` comes from Friedmann's equation with the matter at this place. The numbers `C i` do not depend on the state or on `K`. -/
theorem own_times (ab : ∀ i, α i < β i) (α0 : ∀ i, 0 ≤ α i) (pos : ∀ i, ∀ a ∈ Icc (α i) (β i), 0 < friedmann (r i) (m i) (k i) e a) (sH : ∀ i, adjoint (H i) = H i) (com : ∀ i j, i ≠ j → H i * H j = H j * H i) :
    ∃ τ σ : ι → ℝ → ℝ, (∀ i, τ i (α i) = 0 ∧ σ i (α i) = 0) ∧ (∀ i, ∀ a ∈ Icc (α i) (β i), HasDerivAt (τ i) (a / speed (r i) (m i) (k i) e a) a ∧ HasDerivAt (σ i) (speed (r i) (m i) (k i) e a) a) ∧
      ∃ C K₀ : ι → ℝ, (∀ i, 0 ≤ C i ∧ 0 < K₀ i) ∧ ∀ K : ι → ℝ, (∀ i, K₀ i ≤ K i) → ∀ X : (ι → Bool) → (ι → ℝ) → W, Places K (fun i => speed (r i) (m i) (k i) e) (fun i => filled (H i) 0) α β X →
        ∃ Φ : (ι → Bool) → (ι → ℝ) → W, (∀ w i t, HasDerivAt (fun s => Φ w (update t i s)) (-(Complex.I • H i (Φ w t))) (t i)) ∧
          ∀ a, Inside α β a → ‖whole K (fun i => speed (r i) (m i) (k i) e) σ X a - exact_whole (fun w a => Φ w fun i => if w i then τ i (a i) else -τ i (a i)) a‖ ≤ (∏ i, (1 + C i / K i) - 1) * ‖whole K (fun i => speed (r i) (m i) (k i) e) σ X α‖ := by
  have s0 : adjoint (0 : W →L[ℂ] W) = 0 := map_zero _
  choose δ P P₂ M M₁ K₀ δ0 K00 c using fun i => calm (ab i) (α0 i) (pos i) (sH i) s0
  have sp : ∀ i, ∀ a ∈ Icc (α i) (β i), speed (r i) (m i) (k i) e a ≠ 0 := fun i a ha => (Real.sqrt_pos.mpr (pos i a ha)).ne'
  choose τ τ0 dτ using fun i => road (ab i).le (g := fun a => a / speed (r i) (m i) (k i) e a) (continuousOn_id.div (speed_cont _ _ _ _).continuousOn (sp i))
  let n : ι → ℝ := fun i => number (δ i) (P i) (P₂ i) (M i) (M₁ i) (speed (r i) (m i) (k i) e (α i)) (β i - α i) (P i / δ i * β i - P i / δ i * α i)
  refine ⟨τ, fun i => phase (r i) (m i) (k i) e (α i), fun i => ⟨τ0 i, intervalIntegral.integral_same⟩, fun i a ha => ⟨dτ i a ha, phase_moves _ _ _ _ _ _⟩, fun i => √(2 * |n i|), K₀, fun i => ⟨Real.sqrt_nonneg _, K00 i⟩, fun K hK X o => ?_⟩
  have q := fun i => c i (K i) (hK i)
  choose Φ Φ0 dΦ using fun w : ι → Bool => many_lives sH com (part K (fun i => speed (r i) (m i) (k i) e) (fun i => phase (r i) (m i) (k i) e (α i)) X w α)
  refine ⟨Φ, dΦ, fun a ha => ?_⟩
  let T : (ι → Bool) → (ι → ℝ) → ι → ℝ := fun w a i => if w i then τ i (a i) else -τ i (a i)
  have up : ∀ w a i s, T w (update a i s) = update (T w a) i (if w i then τ i s else -τ i s) := fun w a i s => by
    funext j
    rcases eq_or_ne j i with rfl | ne
    · simp only [T, update_self]
    · simp only [T, update_of_ne ne]
  have f : Fingers (fun i => speed (r i) (m i) (k i) e) (fun i => filled (H i) 0) α β fun w a => Φ w (T w a) := ⟨fun i w a ha => by
    simp only [up]
    have d := dΦ w i (T w a)
    have b : HasDerivAt (fun s => if w i then τ i s else -τ i s) ((if w i then (1 : ℝ) else -1) * (a i / speed (r i) (m i) (k i) e (a i))) (a i) := by
      cases w i
      · simpa using (dτ i (a i) (ha i)).neg
      · simpa using dτ i (a i) (ha i)
    have := HasDerivAt.scomp (a i) (g₁ := fun s => Φ w (update (T w a) i s)) (h := fun s => if w i then τ i s else -τ i s) d b
    refine this.congr_deriv ?_
    rw [pull, filled, add_zero, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply]
    simp only [← Complex.coe_smul]
    cases w i
    · simp only [Bool.false_eq_true, if_false]
      push_cast
      match_scalars
      ring
    · simp only [if_true]
      push_cast
      match_scalars
      ring⟩
  refine every_place (c := fun i => √(2 * |n i|) / K i) ab q o f (fun w => ?_) (fun i => div_nonneg (Real.sqrt_nonneg _) (q i).K0.le) (fun i => ?_) ha
  · have : T w α = 0 := by
      funext i
      simp only [T, τ0, neg_zero, ite_self, Pi.zero_apply]
    rw [this, Φ0]
  · rw [div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
    have := le_abs_self (n i)
    have K2 := (q i).K0
    gcongr

#print axioms passes_all
#print axioms many_lives
#print axioms own_times
end Owntimes
