import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Changes that add up to something finite settle. -/
namespace Settle
open Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The size of y grows at most by the factor that e allows. -/
theorem grows {y y' : ℝ → F} {G e : ℝ → ℝ} {c a t : ℝ} (at' : a ≤ t)
    (hy : ∀ s ∈ Set.Icc a t, HasDerivAt y (y' s) s) (hG : ∀ s ∈ Set.Icc a t, HasDerivAt G (e s) s)
    (h : ∀ s ∈ Set.Icc a t, ‖y' s‖ ≤ c * e s * ‖y s‖) : ‖y t‖ ≤ ‖y a‖ * Real.exp (c * (G t - G a)) := by
  -- first with a little more room
  have room : ∀ η : ℝ, 0 < η → ‖y t‖ ≤ (‖y a‖ + η) * Real.exp (c * (G t - G a) + η * (t - a)) := fun η hη => by
    let B : ℝ → ℝ := fun s => (‖y a‖ + η) * Real.exp (c * (G s - G a) + η * (s - a))
    have K : 0 < ‖y a‖ + η := by have := norm_nonneg (y a); linarith
    have dB : ∀ s ∈ Set.Icc a t, HasDerivAt B ((c * e s + η) * B s) s := fun s hs => by
      have h1 : HasDerivAt (fun s => c * (G s - G a) + η * (s - a)) (c * e s + η) s := by
        simpa using (((hG s hs).sub_const (G a)).const_mul c).add (((hasDerivAt_id s).sub_const a).const_mul η)
      convert (h1.exp).const_mul (‖y a‖ + η) using 1
      simp only [B]; ring
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := y) (f' := y') (B := B) (B' := fun s => (c * e s + η) * B s)
      (fun s hs => (hy s hs).continuousAt.continuousWithinAt) (fun s hs => (hy s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) ?_
      (fun s hs => (dB s hs).continuousAt.continuousWithinAt) (fun s hs => (dB s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) ?_ ⟨at', le_rfl⟩
    · simp [B, hη.le]
    · intro s hs eq
      have := h s ⟨hs.1, hs.2.le⟩
      have pos : 0 < B s := mul_pos K (Real.exp_pos _)
      rw [eq] at this
      nlinarith [mul_pos hη pos]
  have lim : Tendsto (fun η : ℝ => (‖y a‖ + η) * Real.exp (c * (G t - G a) + η * (t - a))) (𝓝[>] 0) (𝓝 (‖y a‖ * Real.exp (c * (G t - G a)))) := by
    have : ContinuousAt (fun η : ℝ => (‖y a‖ + η) * Real.exp (c * (G t - G a) + η * (t - a))) 0 := by fun_prop
    have := this.tendsto
    simp only [add_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => room η hη)

/-- **Changes that add up to something finite settle.** If y changes at most at
    the rate c e(s) times its size, and the e(s) add up to something finite, then
    y has a limit. The limit is zero only if y is zero throughout. -/
theorem settles [CompleteSpace F] {y y' : ℝ → F} {G e : ℝ → ℝ} {c a g : ℝ} (c0 : 0 ≤ c)
    (hy : ∀ s, a ≤ s → HasDerivAt y (y' s) s) (hG : ∀ s, a ≤ s → HasDerivAt G (e s) s) (e0 : ∀ s, a ≤ s → 0 ≤ e s)
    (hg : ∀ s, a ≤ s → G s ≤ g) (h : ∀ s, a ≤ s → ‖y' s‖ ≤ c * e s * ‖y s‖) :
    ∃ L, Tendsto y atTop (𝓝 L) ∧ (L = 0 → ∀ s, a ≤ s → y s = 0) := by
  have mono : MonotoneOn G (Set.Ici a) := monotoneOn_of_deriv_nonneg (convex_Ici a) (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hG s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => by
      rw [(hG s (interior_subset hs)).deriv]; exact e0 s (interior_subset hs)
  let K := ‖y a‖ * Real.exp (c * (g - G a))
  have K0 : 0 ≤ K := by positivity
  have bound : ∀ s, a ≤ s → ‖y s‖ ≤ K := fun s hs => by
    refine (grows hs (fun r hr => hy r hr.1) (fun r hr => hG r hr.1) fun r hr => h r hr.1).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith [hg s hs]) c0
  have near : ∀ s t, a ≤ s → s ≤ t → ‖y t - y s‖ ≤ c * K * (G t - G s) := fun s t hs st => by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun r => y r - y s) (f' := y') (B := fun r => c * K * (G r - G s)) (B' := fun r => c * K * e r) (a := s) (b := t)
      (fun r hr => ((hy r (hs.trans hr.1)).sub_const _).continuousAt.continuousWithinAt) (fun r hr => ((hy r (hs.trans hr.1)).sub_const _).hasDerivWithinAt) (by simp)
      (fun r hr => (((hG r (hs.trans hr.1)).sub_const _).const_mul _).continuousAt.continuousWithinAt) (fun r hr => (((hG r (hs.trans hr.1)).sub_const _).const_mul _).hasDerivWithinAt) ?_ ⟨st, le_rfl⟩
    intro r hr
    have ar := hs.trans hr.1
    calc ‖y' r‖ ≤ c * e r * ‖y r‖ := h r ar
      _ ≤ c * e r * K := mul_le_mul_of_nonneg_left (bound r ar) (mul_nonneg c0 (e0 r ar))
      _ = c * K * e r := by ring
  -- G has a limit
  let G₁ : ℝ → ℝ := fun s => G (max a s)
  have m1 : Monotone G₁ := fun s t st => mono (Set.mem_Ici.mpr (le_max_left _ _)) (Set.mem_Ici.mpr (le_max_left _ _)) (max_le_max_left a st)
  have b1 : BddAbove (Set.range G₁) := ⟨g, by rintro _ ⟨s, rfl⟩; exact hg _ (le_max_left _ _)⟩
  have l1 := tendsto_atTop_ciSup m1 b1
  have cK : 0 ≤ c * K := mul_nonneg c0 K0
  have step : ∀ N t, N ≤ t → ‖y (max a t) - y (max a N)‖ ≤ c * K * ((⨆ s, G₁ s) - G₁ N) := fun N t Nt =>
    (near _ _ (le_max_left _ _) (max_le_max_left a Nt)).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (le_ciSup b1 t) _) cK)
  have cau : CauchySeq fun s => y (max a s) := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (c * K * ((⨆ s, G₁ s) - G₁ N))) (fun n m N hn hm => ?_) ?_
    · have := dist_triangle_right (y (max a n)) (y (max a m)) (y (max a N))
      rw [dist_eq_norm (y (max a n)) (y (max a N)), dist_eq_norm (y (max a m)) (y (max a N))] at this
      linarith [step N n hn, step N m hm]
    · have := ((l1.const_sub (⨆ s, G₁ s)).const_mul (c * K)).const_mul 2
      simpa using this
  obtain ⟨L, hL₁⟩ := cauchySeq_tendsto_of_complete cau
  have hL : Tendsto y atTop (𝓝 L) := hL₁.congr' ((eventually_ge_atTop a).mono fun s hs => by simp only [max_eq_right hs])
  refine ⟨L, hL, fun L0 s hs => ?_⟩
  -- run backwards from a large size
  have back : ∀ t, s ≤ t → ‖y s‖ ≤ ‖y t‖ * Real.exp (c * (g - G a)) := fun t st => by
    have r := grows (y := fun r => y (-r)) (y' := fun r => -y' (-r)) (G := fun r => -G (-r)) (e := fun r => e (-r)) (c := c) (a := -t) (t := -s) (by linarith)
      (fun r hr => by
        have := (hy (-r) (by linarith [hr.2])).scomp r (hasDerivAt_neg r)
        simpa using this)
      (fun r hr => by
        have := ((hG (-r) (by linarith [hr.2])).comp r (hasDerivAt_neg r)).neg
        simpa using this)
      (fun r hr => by simpa using h (-r) (by linarith [hr.2]))
    simp only [neg_neg] at r
    refine r.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ c0)) (norm_nonneg _))
    linarith [hg t (hs.trans st), mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs]
  have z : Tendsto (fun t => ‖y t‖ * Real.exp (c * (g - G a))) atTop (𝓝 0) := by
    have := hL.norm.mul_const (Real.exp (c * (g - G a)))
    simpa [L0] using this
  exact norm_le_zero_iff.mp (ge_of_tendsto z ((eventually_ge_atTop s).mono back))

#print axioms grows
#print axioms settles
end Settle
