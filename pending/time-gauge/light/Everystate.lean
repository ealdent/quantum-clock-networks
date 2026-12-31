import Nothingacts

/- **Matter in strong light always changes.** Take light of one frequency. A state of the matter can be left alone by this light and by the energy of the matter. If this happens for no state of the matter and no light of this frequency (`Bright`), then the matter changes in every division into histories in which it has a state of its own (`division_moves`). The amount is at least a fixed number times the strength of the light in the histories. There is no exception for matter in equilibrium. `Bright` fails if several waves of this frequency act on the matter in the same way, because they can cancel each other at its place. `Anylight` has a weaker condition that allows this. -/
namespace Everystate
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Waveclocks (Field law beside)
open Standstill Restless Onlyeven Samepitch Ownstate Pushed Nothingacts

section least
variable {κ : Type*} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {s : Finset κ}

/-- **No light of the frequency `v` leaves a state alone.** Take any state `q` of the matter and any light with this frequency, with the amplitudes `z k`. If the energy `h` and the common force of this light, in both directions, turn `q` only into multiples of `q`, then the light is dark: all its amplitudes are zero. -/
def Bright (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (s : Finset κ) (f : κ → ℝ) (v : ℝ) : Prop :=
  ∀ q : Q, ‖q‖ = 1 → ∀ z : κ → ℂ, (∃ c : ℂ, h q = c • q) → (∃ c : ℂ, force a s f v z q = c • q) → (∃ c : ℂ, adjoint (force a s f v z) q = c • q) → ∀ k ∈ s, f k = v → z k = 0

/-- If only one wave has this frequency, the condition is that no state is left alone by `h`, by the interaction `a i` and by its reverse. -/
theorem bright_one {h : Q →L[ℂ] Q} {a : κ → Q →L[ℂ] Q} {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) (none : ∀ q : Q, ‖q‖ = 1 → (∃ c : ℂ, h q = c • q) → (∃ c : ℂ, a i q = c • q) → (∃ c : ℂ, adjoint (a i) q = c • q) → False) : Bright h a s f (f i) := fun q one z e1 e2 e3 k hk fk => by
  obtain rfl := single k hk fk
  by_contra z0
  have F : force a s f (f k) z = z k • a k := by
    rw [force]
    exact Finset.sum_eq_single_of_mem k (Finset.mem_filter.mpr ⟨hk, rfl⟩) fun l hl ne => absurd (single l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2) ne
  have z1 : conj (z k) ≠ 0 := (map_ne_zero _).mpr z0
  obtain ⟨c, e2⟩ := e2
  obtain ⟨d, e3⟩ := e3
  rw [F, ContinuousLinearMap.smul_apply] at e2
  rw [F, map_smulₛₗ, ContinuousLinearMap.smul_apply] at e3
  refine none q one e1 ⟨(z k)⁻¹ * c, ?_⟩ ⟨(conj (z k))⁻¹ * d, ?_⟩
  · rw [mul_smul, ← e2, smul_smul, inv_mul_cancel₀ z0, one_smul]
  · rw [mul_smul, ← e3]
    show _ = (conj (z k))⁻¹ • (conj (z k)) • _
    rw [smul_smul, inv_mul_cancel₀ z1, one_smul]

/-- What the energy, the light and the reversed light do to the state `q`, all together. -/
noncomputable def hit (h A : Q →L[ℂ] Q) (q : Q) : ℝ := ‖pushed h q‖ + (‖pushed A q‖ + ‖pushed (adjoint A) q‖)

theorem hit_nonneg (h A : Q →L[ℂ] Q) (q : Q) : 0 ≤ hit h A q := by unfold hit; positivity

/-- Weaker light does less, but the energy does the same. -/
theorem hit_scale (h A : Q →L[ℂ] Q) (q : Q) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) : r * hit h A q ≤ hit h ((r : ℂ) • A) q := by
  have e : adjoint ((r : ℂ) • A) = (r : ℂ) • adjoint A := by rw [map_smulₛₗ, Complex.conj_ofReal]
  rw [hit, hit, e, pushed_smul, pushed_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg r0]
  have := mul_le_of_le_one_left (norm_nonneg (pushed h q)) r1
  linarith

/-- The common force for amplitudes that are given only for the waves of the frequency `v`. -/
noncomputable def among (a : κ → Q →L[ℂ] Q) (C : Finset κ) (z : C → ℂ) : Q →L[ℂ] Q := ∑ k : C, z k • a k

omit [CompleteSpace Q] in
theorem among_force (a : κ → Q →L[ℂ] Q) (v : ℝ) (z : κ → ℂ) : among a (s.filter fun k => f k = v) (fun k => z k) = force a s f v z := by
  rw [among, force]
  exact Finset.sum_coe_sort (s.filter fun k => f k = v) fun k => z k • a k

omit [CompleteSpace Q] in
theorem among_smul (a : κ → Q →L[ℂ] Q) (C : Finset κ) (c : ℂ) (z : C → ℂ) : among a C (c • z) = c • among a C z := by
  rw [among, among, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem hit_cont (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (C : Finset κ) : Continuous fun p : Q × (C → ℂ) => hit h (among a C p.2) p.1 := by
  have c : Continuous fun p : Q × (C → ℂ) => among a C p.2 := continuous_finset_sum _ fun k _ => ((continuous_apply k).comp continuous_snd).smul continuous_const
  have push : ∀ F : Q × (C → ℂ) → Q →L[ℂ] Q, Continuous F → Continuous fun p => ‖pushed (F p) p.1‖ := fun F hF => by
    have d : Continuous fun p : Q × (C → ℂ) => F p p.1 := hF.clm_apply continuous_fst
    exact (d.sub ((continuous_fst.inner d).smul continuous_fst)).norm
  exact (push (fun _ => h) continuous_const).add ((push _ c).add (push _ ((adjoint (𝕜 := ℂ) (E := Q) (F := Q)).continuous.comp c)))

/-- **There is a least amount.** If no light of this frequency leaves a state alone, then energy and light together do at least `c` times the amplitude of the light to every state. -/
theorem least [FiniteDimensional ℂ Q] {h : Q →L[ℂ] Q} {a : κ → Q →L[ℂ] Q} {v : ℝ} (bright : Bright h a s f v) : ∃ c : ℝ, 0 < c ∧ ∀ q : Q, ‖q‖ = 1 → ∀ z : κ → ℂ, (∀ k, ‖z k‖ ≤ 1) → ∀ k ∈ s, f k = v → c * ‖z k‖ ≤ hit h (force a s f v z) q := by
  classical
  set C := s.filter fun k => f k = v with hC
  have := FiniteDimensional.proper ℂ Q
  let K : Set (Q × (C → ℂ)) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  have compact : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have floor : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, c ≤ hit h (among a C p.2) p.1 := by
    by_cases ne : K.Nonempty
    · obtain ⟨p, hp, min⟩ := compact.exists_isMinOn ne (hit_cont h a C).continuousOn
      refine ⟨hit h (among a C p.2) p.1, lt_of_le_of_ne (hit_nonneg _ _ _) fun e => ?_, fun p' hp' => min hp'⟩
      have one : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1
      have two : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
      rw [hit] at e
      have n1 := norm_nonneg (pushed h p.1)
      have n2 := norm_nonneg (pushed (among a C p.2) p.1)
      have n3 := norm_nonneg (pushed (adjoint (among a C p.2)) p.1)
      let z : κ → ℂ := fun k => if hk : k ∈ C then p.2 ⟨k, hk⟩ else 0
      have hz : (fun k : C => z k) = p.2 := funext fun k => by simp [z]
      have F : force a s f v z = among a C p.2 := by rw [← among_force, hz]
      have all := bright p.1 one z ((pushed_zero one).mp (norm_eq_zero.mp (by linarith))) (by rw [F]; exact (pushed_zero one).mp (norm_eq_zero.mp (by linarith))) (by rw [F]; exact (pushed_zero one).mp (norm_eq_zero.mp (by linarith)))
      have zero : p.2 = 0 := by
        rw [← hz]
        exact funext fun k => all k (Finset.mem_filter.mp k.2).1 (Finset.mem_filter.mp k.2).2
      rw [zero, norm_zero] at two
      exact zero_ne_one two
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ ne⟩
  obtain ⟨c, c0, floor⟩ := floor
  refine ⟨c, c0, fun q one z z1 k hk fk => ?_⟩
  have hkC : k ∈ C := Finset.mem_filter.mpr ⟨hk, fk⟩
  set u : C → ℂ := fun k => z k with hu
  have le : ‖z k‖ ≤ ‖u‖ := norm_le_pi_norm u ⟨k, hkC⟩
  by_cases z0 : ‖u‖ = 0
  · rw [le_antisymm (le.trans z0.le) (norm_nonneg _), mul_zero]
    exact hit_nonneg _ _ _
  have u1 : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => z1 k
  have uC : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z0
  have m := floor (q, (‖u‖ : ℂ)⁻¹ • u) ⟨mem_sphere_zero_iff_norm.mpr one, mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ z0])⟩
  have l := hit_scale h (among a C ((‖u‖ : ℂ)⁻¹ • u)) q (norm_nonneg u) u1
  rw [← among_smul, smul_smul, mul_inv_cancel₀ uC, one_smul, hu, among_force] at l
  refine le_trans ?_ l
  rw [mul_comm]
  exact mul_le_mul le m c0.le (norm_nonneg _)

end least

section main
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {s : Finset κ} {γ : ℝ}

/-- **In every division with own states, the matter changes as much as the light is strong.** The matter has finitely many levels, the energy `h` and the interactions `a k`. No light with the frequency of the wave `i` leaves a state of the matter alone (`Bright`). Then there is a number `c > 0` with the following property. For every error `δ` there are a time `T` and an error `ε`. Take *any* division of a state of light and matter into histories in which the matter has a state of its own (`Owned`, up to `T` and `ε`). If every quantity of the matter with a size of at most one changes in these histories by at most `y`, added up over them (`Calm`), then `y` is at least `c` times the mean amplitude in the histories of each wave with this frequency, up to `δ`. -/
theorem division_moves (sp : Spaced f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (bright : Bright h a s f (f i)) : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ε ≤ δ ∧ ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q),
    Inside E → (∀ v, Continuous fun t => R t v) → (∀ x, U 0 x = x) → (∀ B, Rate R (E B) (E (Complex.I • acts h B))) → Owned f R U E a N s Φ T ε χ w ρ q → ∀ y, Calm U E χ T y →
      ∀ k ∈ s, f k = f i → c * ∑ j, ρ j k * ‖χ j‖ ^ 2 ≤ y + δ := by
  obtain ⟨c, c0, floor⟩ := least bright
  set G := ∑ k ∈ s, ‖a k‖ with hG
  have G0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have fi : 0 < f i := sp.pos.trans_le (sp.high i hi)
  set L := f i + 2 * ‖h‖ + 4 * G with hL
  have L0 : 0 < L := by positivity
  set D := 3 * (Module.finrank ℂ Q : ℝ) ^ 2 * L + 1 with hD
  have D0 : 0 < D := by positivity
  refine ⟨c / D, div_pos c0 D0, fun δ δ0 => ?_⟩
  obtain ⟨T, ε, T0, ε0, le, all⟩ := own_pushed (W := W) sp h a (δ := min δ (L * δ)) (lt_min δ0 (mul_pos L0 δ0))
  refine ⟨T, ε, T0, ε0, le.trans (min_le_left _ _), fun E R U N Φ J _ χ w ρ q hE cont start rate own y calm k hk fk => ?_⟩
  have y0 := calm_pos calm T0.le
  obtain ⟨p1, p2⟩ := all E R U N Φ J _ χ w ρ q hE cont start rate own y calm
  obtain ⟨p2, p3⟩ := p2 i hi
  have each : c * ∑ j, ρ j k * ‖χ j‖ ^ 2 ≤ ∑ j, ‖χ j‖ ^ 2 * hit h (force a s f (f i) fun k => ρ j k * w j k) (q j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := floor (q j) (own.unit j) (fun k => ρ j k * w j k) (force_le own j) k hk fk
    rw [norm_mul, own.phases, mul_one, Complex.norm_real, Real.norm_of_nonneg (own.strengths j k).1] at this
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left this (sq_nonneg ‖χ j‖))
  have sum : ∑ j, ‖χ j‖ ^ 2 * hit h (force a s f (f i) fun k => ρ j k * w j k) (q j) ≤ (Module.finrank ℂ Q : ℝ) ^ 2 * (3 * (y * L + L * δ)) := by
    simp only [hit, mul_add, Finset.sum_add_distrib] at p1 p2 p3 ⊢
    have m := mul_le_mul_of_nonneg_left (min_le_right δ (L * δ)) (sq_nonneg (Module.finrank ℂ Q : ℝ))
    have n : 0 ≤ (Module.finrank ℂ Q : ℝ) ^ 2 * (y * f i) := by positivity
    simp only [hL] at p1 p2 p3 m ⊢
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ D0]
  refine (each.trans sum).trans ?_
  have : (Module.finrank ℂ Q : ℝ) ^ 2 * (3 * (y * L + L * δ)) = (y + δ) * (D - 1) := by rw [hD]; ring
  rw [this]
  have : 0 ≤ y + δ := by positivity
  linarith

end main

#print axioms bright_one
#print axioms hit_nonneg
#print axioms hit_scale
#print axioms among_force
#print axioms among_smul
#print axioms hit_cont
#print axioms least
#print axioms division_moves
end Everystate
