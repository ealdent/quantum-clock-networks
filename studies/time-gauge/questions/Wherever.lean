import Neighbours

/- A closed universe with energy that is nowhere negative. What `Neighbours` shows near one place where the rates of the clocks vary is put together here for all such places. -/
namespace Wherever
open Typical Bare Beats Generate Solved Filter Stretched Charts Set Uneven Neighbours
open scoped InnerProductSpace Topology ContDiff NNReal

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [T2Space X] {n : WithTop ℕ∞} {P : Set (OpenPartialHomeomorph X E)}
  {V : (X → ℝ) → ℝ → J →ₗᵢ[ℂ] J} {U : (X ≃ₜ X) → J →ₗᵢ[ℂ] J} {D : Submodule ℂ J} {H : (X → ℝ) → D →ₗ[ℂ] J}

/-- **Where the energy is nowhere negative, nothing comes back with energy where the clocks disagree.** On a closed space with energy that is nowhere negative, a state that comes back has the mean energy zero, from the start, for all rates that are zero outside the places where the rates of the clocks vary. Nothing is asked of its later energies. -/
theorem upright [CompactSpace X] (w : Theory P n V U D H) (up : Upright P n D H) (one : 1 ≤ n) (fin : n ≤ ∞) {N : X → ℝ} (hN : Rates P n N) (x : D) {s : ℕ → ℝ} (inf : Tendsto (fun k => |s k|) atTop atTop) (back : (x : J) ∈ AllOrNone.Along (V N) s)
    {f : X → ℝ} (hf : Smooth P n f) (hv : ∀ p ∈ tsupport f, Varies P N p) : (⟪(x : J), H f x⟫_ℂ).re = 0 := by
  have sum : ∀ {f g}, Smooth P n f → Smooth P n g → ∀ r : ℝ, (⟪(x : J), H (f + r • g) x⟫_ℂ).re = (⟪(x : J), H f x⟫_ℂ).re + r * (⟪(x : J), H g x⟫_ℂ).re := fun hf hg r => by
    rw [w.sum hf hg, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  refine pieces w.atlas fin (Q := fun f => (⟪(x : J), H f x⟫_ℂ).re = 0) ?_ (fun f g hf hg h h' => ?_) hf (isClosed_tsupport f).isCompact fun p hp => ?_
  · show (⟪(x : J), H 0 x⟫_ℂ).re = 0
    have := sum hN.1 hN.1 (-1)
    rw [show N + (-1 : ℝ) • N = 0 by ext p; show N p + -1 * N p = 0; ring] at this
    rw [this]; ring
  · show (⟪(x : J), H (f + g) x⟫_ℂ).re = 0
    have h : (⟪(x : J), H f x⟫_ℂ).re = 0 := h
    have h' : (⟪(x : J), H g x⟫_ℂ).re = 0 := h'
    have := sum hf hg 1
    rw [one_smul] at this
    rw [this, h, h']; ring
  · obtain ⟨c, hc, hs, slope⟩ := hv p hp
    obtain ⟨W, hW, e⟩ := nothing w up one hN hc hs slope
    obtain ⟨χ, sχ, χ0, χW, χ1⟩ := bump_at w.atlas fin hW
    refine ⟨{q | χ q = 1}, χ1, fun g hg gW => ?_⟩
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (smooth_cont w.atlas hg).continuousOn
    have z := e s inf x back χ sχ χ0 χW
    have b : ∀ r : ℝ, |r| = 1 → 0 ≤ r * (⟪(x : J), H g x⟫_ℂ).re := fun r hr => by
      have h := up (C • χ + r • g) (smooth_add (smooth_smul sχ C) (smooth_smul hg r)) (fun q => by
        show 0 ≤ C * χ q + r * g q
        by_cases hq : q ∈ tsupport g
        · have h1 : χ q = 1 := gW hq
          have h2 : |r * g q| ≤ C := by rw [abs_mul, hr, one_mul]; exact hC q (mem_univ q)
          rw [h1]; linarith [(abs_le.mp h2).1]
        · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, add_zero]
          exact mul_nonneg ((norm_nonneg _).trans (hC q (mem_univ q))) (χ0 q)) x
      rw [sum (smooth_smul sχ C) hg] at h
      have h3 := sum (smooth_smul sχ 0) sχ C
      rw [zero_smul, zero_add] at h3
      have h4 := sum sχ sχ (-1)
      rw [show χ + (-1 : ℝ) • χ = 0 by ext p; show χ p + -1 * χ p = 0; ring] at h4
      rw [h3, h4, z] at h
      linarith
    have b1 := b 1 abs_one
    have b2 := b (-1) (by rw [abs_neg, abs_one])
    linarith

/-- **Time for ever from uneven clocks in a closed universe.** Let the places act on each other in any way and let the energy be nowhere negative. Let there be one state with some of its energy at places where the clocks disagree. Then, in every state of the universe that the motion with these rates does not change, almost all questions tell time and law, for ever, and they tell one time. -/
theorem clocks [CompactSpace X] (w : Theory P n V U D H) (up : Upright P n D H) (one : 1 ≤ n) (fin : n ≤ ∞) {N : X → ℝ} (hN : Rates P n N) {x : D} {f : X → ℝ} (hf : Smooth P n f) (hv : ∀ p ∈ tsupport f, Varies P N p) (some : (⟪(x : J), H f x⟫_ℂ).re ≠ 0)
    (dense : Dense (D : Set J)) {ψ : D →ₗ[ℂ] ℂ} (proper : Decided.State ψ) (inv : ∀ t (d : D), ψ ⟨V N t (d : J), w.stays hN t d⟩ = ψ d) {S : Type} [Fintype S] (k : S → ℕ) :
    Chance.Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells (V N) D.subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (V N) D.subtypeₗᵢ (q s) (q s')} := by
  have dr : DenseRange D.subtypeₗᵢ := by
    show Dense (Set.range fun d : D => (d : J))
    rw [show Set.range (fun d : D => (d : J)) = (D : Set J) from Subtype.range_coe]; exact dense
  exact Chance.many (w.world hN inv) dr proper (x := x) (fun s inf back => some (upright w up one fin hN x inf back hf hv)) k

#print axioms upright
#print axioms clocks
end Wherever
