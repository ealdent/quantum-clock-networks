import Everystate

/- **Ordinary light can have many waves of one frequency.** They come from all directions, with two polarizations each. `Everystate.Bright` asks that no light of one frequency leaves a state of the matter alone, whatever its waves are. This is too much if several waves act on the matter in the same way. Such waves can cancel each other at the place of the matter, and then there is light but no force. Here the condition speaks only about light that has a force on the matter (`Wakes`). Then the energy and the light together do at least a fixed number times this force to every state (`least_force`). For matter that acts on all waves by one quantity, for example by its dipole, the number of waves does not matter any more (`one_dipole`). -/
namespace Anylight
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Standstill Restless Onlyeven Samepitch Pushed Nothingacts Everystate

variable {κ : Type*} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {s : Finset κ}

/-- **Light of the frequency `v` that has a force on the matter leaves none of its states alone.** Take any state `q` of the matter and any light with this frequency, with the amplitudes `z k`. If the energy `h` and the common force of this light, in both directions, turn `q` only into multiples of `q`, then this light has no force on the matter at all. -/
def Wakes (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (s : Finset κ) (f : κ → ℝ) (v : ℝ) : Prop :=
  ∀ q : Q, ‖q‖ = 1 → ∀ z : κ → ℂ, (∃ c : ℂ, h q = c • q) → (∃ c : ℂ, force a s f v z q = c • q) → (∃ c : ℂ, adjoint (force a s f v z) q = c • q) → force a s f v z = 0

/-- This asks for less than `Bright`. -/
theorem bright_wakes {h : Q →L[ℂ] Q} {a : κ → Q →L[ℂ] Q} {v : ℝ} (b : Bright h a s f v) : Wakes h a s f v := fun q one z e1 e2 e3 => by
  have all := b q one z e1 e2 e3
  rw [force]
  exact Finset.sum_eq_zero fun k hk => by rw [all k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2, zero_smul]

/-- **Matter that acts on all waves of one frequency by the same quantity `A`**, for example an atom by its dipole. The numbers `r k` say how strongly it acts on each wave, and they can be any numbers. There can be any number of waves. If the energy, `A` and its reverse have no common state that they only multiply by a number, then every light of this frequency that has a force on the matter leaves none of its states alone. -/
theorem one_dipole {h A : Q →L[ℂ] Q} {a : κ → Q →L[ℂ] Q} {v : ℝ} {r : κ → ℂ} (ha : ∀ k ∈ s, f k = v → a k = r k • A) (none : ∀ q : Q, ‖q‖ = 1 → (∃ c : ℂ, h q = c • q) → (∃ c : ℂ, A q = c • q) → (∃ c : ℂ, adjoint A q = c • q) → False) : Wakes h a s f v := fun q one z e1 e2 e3 => by
  set x := ∑ k ∈ s.filter (fun k => f k = v), z k * r k with hx
  have F : force a s f v z = x • A := by
    rw [force, hx, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k hk => by rw [ha k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2, smul_smul]
  by_cases x0 : x = 0
  · rw [F, x0, zero_smul]
  exfalso
  have x1 : conj x ≠ 0 := (map_ne_zero _).mpr x0
  obtain ⟨c, e2⟩ := e2
  obtain ⟨d, e3⟩ := e3
  rw [F, ContinuousLinearMap.smul_apply] at e2
  rw [F, map_smulₛₗ, ContinuousLinearMap.smul_apply] at e3
  refine none q one e1 ⟨x⁻¹ * c, ?_⟩ ⟨(conj x)⁻¹ * d, ?_⟩
  · rw [mul_smul, ← e2, smul_smul, inv_mul_cancel₀ x0, one_smul]
  · rw [mul_smul, ← e3]
    show _ = (conj x)⁻¹ • (conj x) • _
    rw [smul_smul, inv_mul_cancel₀ x1, one_smul]

/-- Stronger light does more. -/
theorem hit_grow (h A : Q →L[ℂ] Q) (q : Q) {r : ℝ} (r1 : 1 ≤ r) : hit h A q ≤ hit h ((r : ℂ) • A) q := by
  have r0 : 0 ≤ r := zero_le_one.trans r1
  have e : adjoint ((r : ℂ) • A) = (r : ℂ) • adjoint A := by rw [map_smulₛₗ, Complex.conj_ofReal]
  rw [hit, hit, e, pushed_smul, pushed_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg r0]
  have := le_mul_of_one_le_left (norm_nonneg (pushed A q)) r1
  have := le_mul_of_one_le_left (norm_nonneg (pushed (adjoint A) q)) r1
  linarith

/-- All forces of light of the frequency `v`. -/
noncomputable def forces (a : κ → Q →L[ℂ] Q) (C : Finset κ) : (C → ℂ) →ₗ[ℂ] (Q →L[ℂ] Q) where
  toFun := among a C
  map_add' x y := by
    simp only [among, Pi.add_apply, add_smul]
    exact Finset.sum_add_distrib
  map_smul' c x := among_smul a C c x

omit [CompleteSpace Q] in
/-- No force is larger than all waves together at their greatest amplitudes. -/
theorem force_small (a : κ → Q →L[ℂ] Q) (v : ℝ) {z : κ → ℂ} (z1 : ∀ k, ‖z k‖ ≤ 1) : ‖force a s f v z‖ ≤ ∑ k ∈ s, ‖a k‖ := by
  rw [force]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) fun _ _ _ => norm_nonneg _))
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (z1 k)

/-- **There is a least amount.** If light of this frequency that has a force leaves no state alone, then energy and light together do at least `c` times the size of the force to every state. -/
theorem least_force [FiniteDimensional ℂ Q] {h : Q →L[ℂ] Q} {a : κ → Q →L[ℂ] Q} {v : ℝ} (wakes : Wakes h a s f v) : ∃ c : ℝ, 0 < c ∧ ∀ q : Q, ‖q‖ = 1 → ∀ z : κ → ℂ, (∀ k, ‖z k‖ ≤ 1) → c * ‖force a s f v z‖ ≤ hit h (force a s f v z) q := by
  classical
  set C := s.filter fun k => f k = v with hC
  let P := LinearMap.range (forces a C)
  have := FiniteDimensional.proper ℂ Q
  have := FiniteDimensional.proper ℂ P
  let K : Set (Q × P) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  have compact : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have cont : Continuous fun p : Q × P => hit h (p.2 : Q →L[ℂ] Q) p.1 := by
    have c : Continuous fun p : Q × P => (p.2 : Q →L[ℂ] Q) := continuous_subtype_val.comp continuous_snd
    have push : ∀ F : Q × P → Q →L[ℂ] Q, Continuous F → Continuous fun p => ‖pushed (F p) p.1‖ := fun F hF => by
      have d : Continuous fun p : Q × P => F p p.1 := hF.clm_apply continuous_fst
      exact (d.sub ((continuous_fst.inner d).smul continuous_fst)).norm
    exact (push (fun _ => h) continuous_const).add ((push _ c).add (push _ ((adjoint (𝕜 := ℂ) (E := Q) (F := Q)).continuous.comp c)))
  have floor : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, c ≤ hit h (p.2 : Q →L[ℂ] Q) p.1 := by
    by_cases ne : K.Nonempty
    · obtain ⟨p, hp, min⟩ := compact.exists_isMinOn ne cont.continuousOn
      refine ⟨hit h (p.2 : Q →L[ℂ] Q) p.1, lt_of_le_of_ne (hit_nonneg _ _ _) fun e => ?_, fun p' hp' => min hp'⟩
      have one : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1
      have two : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
      rw [hit] at e
      have n1 := norm_nonneg (pushed h p.1)
      have n2 := norm_nonneg (pushed (p.2 : Q →L[ℂ] Q) p.1)
      have n3 := norm_nonneg (pushed (adjoint (p.2 : Q →L[ℂ] Q)) p.1)
      obtain ⟨u, hu⟩ := p.2.2
      let z : κ → ℂ := fun k => if hk : k ∈ C then u ⟨k, hk⟩ else 0
      have hz : (fun k : C => z k) = u := funext fun k => by simp [z]
      have F : force a s f v z = (p.2 : Q →L[ℂ] Q) := by rw [← among_force, hz]; exact hu
      have none := wakes p.1 one z ((pushed_zero one).mp (norm_eq_zero.mp (by linarith))) (by rw [F]; exact (pushed_zero one).mp (norm_eq_zero.mp (by linarith))) (by rw [F]; exact (pushed_zero one).mp (norm_eq_zero.mp (by linarith)))
      rw [F] at none
      have : ‖p.2‖ = 0 := (congrArg norm none).trans norm_zero
      rw [this] at two
      exact zero_ne_one two
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ ne⟩
  obtain ⟨c, c0, floor⟩ := floor
  set G := ∑ k ∈ s, ‖a k‖ + 1 with hG
  have G1 : 1 ≤ G := by have := Finset.sum_nonneg fun k (_ : k ∈ s) => norm_nonneg (a k); linarith
  refine ⟨c / G, div_pos c0 (by linarith), fun q one z z1 => ?_⟩
  set F := force a s f v z with hF
  have FG : ‖F‖ ≤ G := (force_small a v z1).trans (by linarith)
  by_cases z0 : ‖F‖ = 0
  · rw [z0, mul_zero]
    exact hit_nonneg _ _ _
  have nC : (‖F‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z0
  have mem : F ∈ P := ⟨fun k => z k, among_force a v z⟩
  have m := floor (q, (‖F‖ : ℂ)⁻¹ • ⟨F, mem⟩) ⟨mem_sphere_zero_iff_norm.mpr one, mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]; exact inv_mul_cancel₀ z0)⟩
  have back : (‖F‖ : ℂ) • ((‖F‖ : ℂ)⁻¹ • F) = F := by rw [smul_smul, mul_inv_cancel₀ nC, one_smul]
  have m' : c ≤ hit h ((‖F‖ : ℂ)⁻¹ • F) q := m
  have div1 : c / G ≤ c := div_le_self c0.le G1
  rcases le_total ‖F‖ 1 with le | ge
  · have l := hit_scale h ((‖F‖ : ℂ)⁻¹ • F) q (norm_nonneg F) le
    rw [back] at l
    refine le_trans ?_ l
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (div1.trans m') (norm_nonneg _)
  · have l := hit_grow h ((‖F‖ : ℂ)⁻¹ • F) q ge
    rw [back] at l
    refine le_trans ?_ (m'.trans l)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left FG c0.le

/-- **How strongly the light of the frequency `v` acts on the matter**, if the waves have the amplitudes `ρ k` and the phases `w k`. This is the size of the common force. Waves that cancel each other do not count. -/
noncomputable def might (a : κ → Q →L[ℂ] Q) (s : Finset κ) (f : κ → ℝ) (v : ℝ) (ρ : κ → ℝ) (w : κ → ℂ) : ℝ := ‖force a s f v fun k => ρ k * w k‖

omit [CompleteSpace Q] in
/-- No light acts more strongly than all waves together at their greatest amplitudes. -/
theorem might_small (a : κ → Q →L[ℂ] Q) (v : ℝ) {ρ : κ → ℝ} {w : κ → ℂ} (z1 : ∀ k, ‖(ρ k : ℂ) * w k‖ ≤ 1) : might a s f v ρ w ≤ ∑ k ∈ s, ‖a k‖ := force_small a v z1

omit [CompleteSpace Q] in
/-- If the matter acts on one wave of this frequency only, this is the amplitude of the wave times the size of what the matter does. -/
theorem might_one (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) {ρ : κ → ℝ} {w : κ → ℂ} (ρ0 : 0 ≤ ρ i) (w1 : ‖w i‖ = 1) : might a s f (f i) ρ w = ρ i * ‖a i‖ := by
  have hi' : i ∈ s.filter fun k => f k = f i := Finset.mem_filter.mpr ⟨hi, rfl⟩
  have rest : ∀ l ∈ s.filter (fun k => f k = f i), l ≠ i → ((ρ l : ℂ) * w l) • a l = 0 := fun l hl ne => absurd (single l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2) ne
  rw [might, force, Finset.sum_eq_single_of_mem i hi' rest, norm_smul, norm_mul, w1, mul_one, Complex.norm_real, Real.norm_of_nonneg ρ0]

#print axioms bright_wakes
#print axioms one_dipole
#print axioms hit_grow
#print axioms force_small
#print axioms least_force
#print axioms might_small
#print axioms might_one
end Anylight
