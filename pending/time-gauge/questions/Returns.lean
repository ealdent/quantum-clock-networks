import Untold
import Kasner

/- The other side. If every state comes back again and again, as close as one likes to what it was, so does every question. Then no time fits the bare set of questions. -/
namespace Returns
open Typical Untold Filter
open scoped InnerProductSpace Topology

/-- Finitely many of the values of `φ` are close to all of them. -/
def Back {X : Type*} [SeminormedAddCommGroup X] (φ : ℝ → X) : Prop := ∀ ε > 0, ∃ F : Finset ℝ, ∀ t, ∃ s ∈ F, ‖φ t - φ s‖ < ε

variable {X Y Z : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]

/-- What changes no more than two things that come back comes back. -/
theorem both {φ : ℝ → X} {χ : ℝ → Y} (a : Back φ) (b : Back χ) {ω : ℝ → Z} {C : ℝ} (h : ∀ s t, ‖ω t - ω s‖ ≤ C * (‖φ t - φ s‖ + ‖χ t - χ s‖)) : Back ω := fun ε e => by
  classical
  have C0 : 0 < |C| + 1 := by positivity
  obtain ⟨F, hF⟩ := a (ε / (4 * (|C| + 1))) (by positivity)
  obtain ⟨G, hG⟩ := b (ε / (4 * (|C| + 1))) (by positivity)
  let near : ℝ × ℝ → ℝ → Prop := fun p t => ‖φ t - φ p.1‖ < ε / (4 * (|C| + 1)) ∧ ‖χ t - χ p.2‖ < ε / (4 * (|C| + 1))
  let r : ℝ × ℝ → ℝ := fun p => if h : ∃ t, near p t then h.choose else 0
  refine ⟨(F ×ˢ G).image r, fun t => ?_⟩
  obtain ⟨x, hx, x'⟩ := hF t
  obtain ⟨y, hy, y'⟩ := hG t
  have ex : ∃ t, near (x, y) t := ⟨t, x', y'⟩
  refine ⟨r (x, y), Finset.mem_image_of_mem r (Finset.mk_mem_product hx hy), ?_⟩
  have n : near (x, y) (r (x, y)) := by simp only [r, dif_pos ex]; exact ex.choose_spec
  obtain ⟨n₁, n₂⟩ := n
  have t₁ := norm_sub_le_norm_sub_add_norm_sub (φ t) (φ x) (φ (r (x, y)))
  have t₂ := norm_sub_le_norm_sub_add_norm_sub (χ t) (χ y) (χ (r (x, y)))
  rw [norm_sub_rev (φ x)] at t₁
  rw [norm_sub_rev (χ y)] at t₂
  have u : ‖φ t - φ (r (x, y))‖ + ‖χ t - χ (r (x, y))‖ < ε / (|C| + 1) := by
    have : ε / (|C| + 1) = 4 * (ε / (4 * (|C| + 1))) := by field_simp
    simp only at n₁ n₂
    linarith
  rw [lt_div_iff₀ C0] at u
  have v : 0 ≤ ‖φ t - φ (r (x, y))‖ + ‖χ t - χ (r (x, y))‖ := by positivity
  have := h (r (x, y)) t
  nlinarith [le_abs_self C, mul_le_mul_of_nonneg_right (le_abs_self C) v]

theorem const (x : X) : Back fun _ : ℝ => x := fun ε e => ⟨{0}, fun t => ⟨0, by simp, by simpa using e⟩⟩

theorem sum {ι : Type*} (s : Finset ι) {φ : ι → ℝ → X} (h : ∀ i, Back (φ i)) : Back fun t => ∑ i ∈ s, φ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : X)
  | insert i s n ih =>
    refine both (h i) ih (C := 1) fun a b => ?_
    rw [Finset.sum_insert n, Finset.sum_insert n, one_mul, add_sub_add_comm]
    exact norm_add_le _ _

/-- What is as close as one likes to something that comes back comes back. -/
theorem limit {φ : ℝ → X} (h : ∀ ε > 0, ∃ χ : ℝ → X, Back χ ∧ ∀ t, ‖φ t - χ t‖ ≤ ε) : Back φ := fun ε e => by
  obtain ⟨χ, b, c⟩ := h (ε / 4) (by positivity)
  obtain ⟨F, hF⟩ := b (ε / 4) (by positivity)
  refine ⟨F, fun t => ?_⟩
  obtain ⟨s, hs, x⟩ := hF t
  refine ⟨s, hs, ?_⟩
  have : φ t - φ s = (φ t - χ t) + (χ t - χ s) - (φ s - χ s) := by abel
  rw [this]
  have a := norm_sub_le ((φ t - χ t) + (χ t - χ s)) (φ s - χ s)
  have a' := norm_add_le (φ t - χ t) (χ t - χ s)
  linarith [c t, c s]

/-- With finitely many dimensions everything that stays bounded comes back. -/
theorem bounded [ProperSpace X] {φ : ℝ → X} {C : ℝ} (h : ∀ t, ‖φ t‖ ≤ C) : Back φ := fun ε e => by
  have tb : TotallyBounded (Set.range φ) := (isCompact_closedBall (0 : X) C).totallyBounded.subset (by rintro _ ⟨t, rfl⟩; rw [mem_closedBall_zero_iff]; exact h t)
  obtain ⟨T, sub, fin, cov⟩ := Metric.finite_approx_of_totallyBounded tb ε e
  have pre : ∀ x ∈ T, ∃ t : ℝ, φ t = x := fun x hx => sub hx
  choose! g hg using pre
  refine ⟨fin.toFinset.image g, fun t => ?_⟩
  obtain ⟨x, hx, hd⟩ := Set.mem_iUnion₂.mp (cov ⟨t, rfl⟩)
  refine ⟨g x, Finset.mem_image_of_mem g (fin.mem_toFinset.mpr hx), ?_⟩
  rw [hg x hx, ← dist_eq_norm]
  exact hd

/-- **Then no time fits.** If a family of questions comes back, there is no time at all that fits the differences between them. -/
theorem no_time {E : ℝ → X} (b : Back E) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) (κ : ℝ) (t' : R → ℝ) : ¬Pace.Fits (fun a b => ‖E (t a) - E (t b)‖) κ t' := fun f => by
  obtain ⟨δ, δ0, h⟩ := f.small 1 one_pos
  obtain ⟨F, hF⟩ := b δ δ0
  choose r hr using bij.2
  -- All times would lie within a distance of one from finitely many.
  obtain ⟨M, hM⟩ := (F.image fun s => t' (r s)).bddAbove
  obtain ⟨a, ha⟩ := f.bij.2 (M + 1)
  obtain ⟨s, hs, n⟩ := hF (t a)
  have l := h a (r s) (by rw [hr]; exact n)
  have m := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun s => t' (r s)) hs))
  rw [ha] at l
  have := (abs_lt.mp l).2
  linarith

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

/-- The states with a sharp energy. -/
def Sharp (V : ℝ → J →ₗᵢ[ℂ] J) (x : J) : Prop := ∃ l : ℝ, ∀ t, V t x = Kasner.phase (t * l) • x

theorem state (full : Dense (Submodule.span ℂ {x | Sharp V x} : Set J)) (x : J) : Back fun t => V t x := by
  have sp : ∀ y ∈ Submodule.span ℂ {x | Sharp V x}, Back fun t => V t y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨l, hl⟩ := h
      refine both (bounded (φ := fun t : ℝ => Kasner.phase (t * l)) fun t => (Kasner.phase_norm _).le) (const (0 : J)) (C := ‖y‖) fun s t => ?_
      rw [hl, hl, ← sub_smul, norm_smul, sub_self, norm_zero, add_zero, mul_comm]
    | zero => simpa using const (0 : J)
    | add y z _ _ a b => exact both a b (C := 1) fun s t => by rw [map_add, map_add, one_mul, add_sub_add_comm]; exact norm_add_le _ _
    | smul z y _ a => exact both a (const (0 : J)) (C := ‖z‖) fun s t => by rw [map_smul, map_smul, ← smul_sub, norm_smul, sub_self, norm_zero, add_zero]
  refine limit fun ε e => ?_
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.mp (full x) ε e
  exact ⟨_, sp y hy, fun t => by rw [← map_sub, (V t).norm_map, ← dist_eq_norm]; exact d.le⟩

/-- **If every state comes back, the bare set of questions has no time.** Take any question with finitely many "yes" states. Whatever time `t'` one gives to the questions that the symmetry makes of it, it does not fit the differences between
    them. -/
theorem none (w : World V ι U H ψ) (back : ∀ x, Back fun t => V t x) (c : Fin k → D) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) (κ : ℝ) (t' : R → ℝ) :
    ¬Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t' := by
  refine no_time (E := asked V ι c) ?_ bij κ t'
  obtain ⟨m, b, n, -, -, p⟩ := parts w c
  rw [funext p]
  refine sum _ fun i => both (back (ι (b i))) (const (0 : J)) (C := 2) fun s r => ?_
  rw [sub_self, norm_zero, add_zero]
  have no : ∀ t, ‖V t (ι (b i))‖ = 1 := fun t => by rw [(V t).norm_map, ι.norm_map, n]
  have sw : ∀ u v : J, ‖swap u v‖ ≤ ‖u‖ * ‖v‖ := fun u v => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
    rw [swap_apply, norm_smul]
    calc _ ≤ ‖u‖ * ‖z‖ * ‖v‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = _ := by ring
  have e : swap (V r (ι (b i))) (V r (ι (b i))) - swap (V s (ι (b i))) (V s (ι (b i))) = swap (V r (ι (b i)) - V s (ι (b i))) (V r (ι (b i))) + swap (V s (ι (b i))) (V r (ι (b i)) - V s (ι (b i))) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, swap_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [e]
  have a := norm_add_le (swap (V r (ι (b i)) - V s (ι (b i))) (V r (ι (b i)))) (swap (V s (ι (b i))) (V r (ι (b i)) - V s (ι (b i))))
  have a₁ := sw (V r (ι (b i)) - V s (ι (b i))) (V r (ι (b i)))
  have a₂ := sw (V s (ι (b i))) (V r (ι (b i)) - V s (ι (b i)))
  rw [no, mul_one] at a₁
  rw [no, one_mul] at a₂
  linarith

/-- This is so if the states with sharp energy make up the universe. -/
theorem sharp (w : World V ι U H ψ) (full : Dense (Submodule.span ℂ {x | Sharp V x} : Set J)) (c : Fin k → D) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) (κ : ℝ) (t' : R → ℝ) :
    ¬Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t' := none w (state full) c bij κ t'

/-- And it is so if the universe has finitely many states. -/
theorem finite [FiniteDimensional ℂ J] (w : World V ι U H ψ) (c : Fin k → D) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) (κ : ℝ) (t' : R → ℝ) :
    ¬Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t' :=
  have : ProperSpace J := FiniteDimensional.proper ℂ J
  none w (fun x => bounded fun t => ((V t).norm_map x).le) c bij κ t'

/-- **An ideal clock has no time either.** Let "yes" at one reading exclude "yes" at every other reading. Then all questions differ equally from each other, and no time fits the differences. -/
theorem ideal {R : Type*} {Q : R → J →L[ℂ] J} (exclude : ∀ a b, a ≠ b → Q a ∘L Q b = 0) (can : ∀ a, ∃ x, x ≠ 0 ∧ Q a x = x) (κ : ℝ) (t' : R → ℝ) : ¬Pace.Fits (fun a b => ‖Q a - Q b‖) κ t' := fun f => by
  have far : ∀ a b, a ≠ b → 1 ≤ ‖Q a - Q b‖ := fun a b n => by
    obtain ⟨x, x0, hx⟩ := can a
    have z : Q b x = 0 := by rw [← hx]; exact DFunLike.congr_fun (exclude b a n.symm) x
    have := (Q a - Q b).le_opNorm x
    rw [ContinuousLinearMap.sub_apply, hx, z, sub_zero] at this
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr x0)
  have k0 := f.pos
  obtain ⟨δ, d, h⟩ := f.first 1 one_pos
  let y := min (δ / 2) (1 / (2 * (κ + 1)))
  have y0 : 0 < y := lt_min (half_pos d) (by positivity)
  obtain ⟨a, ha⟩ := f.bij.2 y
  obtain ⟨b, hb⟩ := f.bij.2 0
  have ab : a ≠ b := fun e => y0.ne' (by rw [← ha, e, hb])
  have e : |t' a - t' b| = y := by rw [ha, hb, sub_zero, abs_of_pos y0]
  have := h a b (by rw [e]; exact (min_le_left _ _).trans_lt (half_lt_self d))
  rw [e] at this
  have g := (abs_le.mp this).2
  have l : y * (2 * (κ + 1)) ≤ 1 := by
    have := min_le_right (δ / 2) (1 / (2 * (κ + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  have := far a b ab
  linarith

#print axioms both
#print axioms bounded
#print axioms no_time
#print axioms state
#print axioms none
#print axioms sharp
#print axioms finite
#print axioms ideal
end Returns
