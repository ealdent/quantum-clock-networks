import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/- What negative energy at large sizes does to the state of everything. No
   assumption on the kind of matter, its interactions or the number of its parts. -/
namespace Fade
open Filter Topology

/-- A number that is not negative, stays bounded and bends upwards at least like
    c/s² times itself goes to zero. -/
theorem bends {f g h : ℝ → ℝ} {a c K : ℝ} (a0 : 0 < a) (c0 : 0 < c) (hf : ∀ s, a ≤ s → HasDerivAt f (g s) s) (hg : ∀ s, a ≤ s → HasDerivAt g (h s) s)
    (low : ∀ s, a ≤ s → c / s ^ 2 * f s ≤ h s) (f0 : ∀ s, a ≤ s → 0 ≤ f s) (fK : ∀ s, a ≤ s → f s ≤ K) : Tendsto f atTop (𝓝 0) := by
  have pos : ∀ {s : ℝ}, a ≤ s → 0 < s := fun h => a0.trans_le h
  have up : ∀ {u u' : ℝ → ℝ}, (∀ s, a ≤ s → HasDerivAt u (u' s) s) → (∀ s, a ≤ s → 0 ≤ u' s) → MonotoneOn u (Set.Ici a) := fun d n =>
    monotoneOn_of_deriv_nonneg (convex_Ici a) (fun s h => (d s h).continuousAt.continuousWithinAt) (fun s h => (d s (interior_subset h)).differentiableAt.differentiableWithinAt)
      fun s h => by rw [(d s (interior_subset h)).deriv]; exact n s (interior_subset h)
  have h0 : ∀ s, a ≤ s → 0 ≤ h s := fun s hs => (mul_nonneg (by positivity) (f0 s hs)).trans (low s hs)
  have mg := up hg h0
  -- it never grows
  have g0 : ∀ s, a ≤ s → g s ≤ 0 := fun s hs => by
    by_contra n
    push_neg at n
    have m : MonotoneOn (fun t => f t - g s * t) (Set.Ici s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici s) (fun t h => ?_) (fun t h => ?_) fun t h => ?_
      all_goals
        have ht : s ≤ t := by first | exact h | exact interior_subset h
        have d : HasDerivAt (fun t => f t - g s * t) (g t - g s * 1) t := (hf t (hs.trans ht)).sub ((hasDerivAt_id t).const_mul (g s))
      · exact d.continuousAt.continuousWithinAt
      · exact d.differentiableAt.differentiableWithinAt
      · rw [d.deriv]; linarith [mg hs (hs.trans ht) ht]
    let t := s + (K + 1) / g s
    have K0 : 0 ≤ K := (f0 s hs).trans (fK s hs)
    have st : s ≤ t := by simp only [t]; have : 0 ≤ (K + 1) / g s := by positivity
                          linarith
    have := m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr st) st
    have e : g s * t = g s * s + (K + 1) := by simp only [t]; field_simp
    simp only [e] at this
    linarith [fK t (hs.trans st), f0 s hs]
  -- so it has a limit
  have anti : AntitoneOn f (Set.Ici a) := fun s hs t ht st => by
    have := up (u := fun s => -f s) (u' := fun s => -g s) (fun s h => (hf s h).neg) (fun s h => by linarith [g0 s h]) hs ht st
    simpa using this
  let F : ℝ → ℝ := fun s => f (max a s)
  have aF : Antitone F := fun s t st => anti (Set.mem_Ici.mpr (le_max_left _ _)) (Set.mem_Ici.mpr (le_max_left _ _)) (max_le_max_left a st)
  have bF : BddBelow (Set.range F) := ⟨0, by rintro _ ⟨s, rfl⟩; exact f0 _ (le_max_left _ _)⟩
  have l1 := tendsto_atTop_ciInf aF bF
  set L := ⨅ s, F s with hL
  have lf : Tendsto f atTop (𝓝 L) := l1.congr' ((eventually_ge_atTop a).mono fun s hs => by simp only [F, max_eq_right hs])
  have fL : ∀ s, a ≤ s → L ≤ f s := fun s hs => by have := ciInf_le bF s; simpa only [F, max_eq_right hs] using this
  have L0 : 0 ≤ L := ge_of_tendsto lf ((eventually_ge_atTop a).mono f0)
  rcases L0.eq_or_lt with z | z
  · rwa [← z] at lf
  -- a limit above zero would make it fall like a logarithm
  exfalso
  have cL : 0 < c * L := mul_pos c0 z
  have m1 : MonotoneOn (fun s => g s + c * L * s⁻¹) (Set.Ici a) := by
    refine up (u' := fun s => h s + c * L * (-(s ^ 2)⁻¹)) (fun s hs => (hg s hs).add ((hasDerivAt_inv (pos hs).ne').const_mul _)) fun s hs => ?_
    have := low s hs
    have k : c / s ^ 2 * L ≤ c / s ^ 2 * f s := mul_le_mul_of_nonneg_left (fL s hs) (by positivity)
    have e : c / s ^ 2 * L = c * L * (s ^ 2)⁻¹ := by field_simp
    linarith
  have fall : ∀ s, a ≤ s → g s ≤ -(c * L * s⁻¹) := fun s hs => by
    have l : Tendsto (fun t : ℝ => c * L * t⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul (c * L)
    have : g s + c * L * s⁻¹ ≤ 0 := by
      refine ge_of_tendsto l ?_
      filter_upwards [eventually_ge_atTop s] with t st
      have := m1 (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr (hs.trans st)) st
      simp only at this
      linarith [g0 t (hs.trans st)]
    linarith
  have m2 : MonotoneOn (fun s => -(f s + c * L * Real.log s)) (Set.Ici a) :=
    up (u' := fun s => -(g s + c * L * s⁻¹)) (fun s hs => ((hf s hs).add ((Real.hasDerivAt_log (pos hs).ne').const_mul _)).neg) fun s hs => by linarith [fall s hs]
  have big := (Real.tendsto_log_atTop.const_mul_atTop cL).eventually_gt_atTop (f a + c * L * Real.log a)
  obtain ⟨s, hs, as⟩ := (big.and (eventually_ge_atTop a)).exists
  have := m2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr as) as
  simp only at this
  linarith [f0 s as]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Nothing lasts where the energy is negative.** Let the whole state obey the
    constraint Ψ'' = -A(s)Ψ, where A(s) is the energy at the size s, with any
    contents. If the mean energy is at most -c/s² at all large sizes, a bounded
    state dies out. -/
theorem fades {Ψ Ψ' : ℝ → E} {A : ℝ → E → E} {a c K : ℝ} (a0 : 0 < a) (c0 : 0 < c) (h1 : ∀ s, a ≤ s → HasDerivAt Ψ (Ψ' s) s)
    (h2 : ∀ s, a ≤ s → HasDerivAt Ψ' (-A s (Ψ s)) s) (neg : ∀ s, a ≤ s → (inner ℂ (Ψ s) (A s (Ψ s))).re ≤ -(c / s ^ 2) * ‖Ψ s‖ ^ 2)
    (bd : ∀ s, a ≤ s → ‖Ψ s‖ ≤ K) : Tendsto Ψ atTop (𝓝 0) := by
  have re : ∀ {f : ℝ → ℂ} {f' : ℂ} {s : ℝ}, HasDerivAt f f' s → HasDerivAt (fun s => (f s).re) f'.re s := fun h =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have sq : ∀ x : E, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x => by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) x; exact this
  have sy : ∀ x y : E, (inner ℂ x y).re = (inner ℂ y x).re := fun x y => by
    rw [← inner_conj_symm]; exact Complex.conj_re _
  have t := bends (f := fun s => ‖Ψ s‖ ^ 2) (g := fun s => 2 * (inner ℂ (Ψ s) (Ψ' s)).re) (h := fun s => 2 * (‖Ψ' s‖ ^ 2 - (inner ℂ (Ψ s) (A s (Ψ s))).re)) (a := a) (c := 2 * c) (K := K ^ 2)
    a0 (by linarith) (fun s hs => by
      have := re ((h1 s hs).inner ℂ (h1 s hs))
      simp only [sq, Complex.add_re, sy (Ψ' s) (Ψ s)] at this
      convert this using 1; ring)
    (fun s hs => by
      have := (re ((h1 s hs).inner ℂ (h2 s hs))).const_mul 2
      convert this using 1
      rw [inner_neg_right, Complex.add_re, Complex.neg_re, sq]; ring)
    (fun s hs => by
      have := neg s hs
      have e : 2 * c / s ^ 2 = 2 * (c / s ^ 2) := by ring
      rw [e]; nlinarith [sq_nonneg ‖Ψ' s‖])
    (fun s _ => sq_nonneg _) (fun s hs => pow_le_pow_left₀ (norm_nonneg _) (bd s hs) 2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := t.sqrt
  simpa using this

/-- **If empty space has a negative energy density, nothing lasts.** The energy
    of empty space is ρ s², where s² is the volume. All other energy, of
    whatever kind, only has to stay bounded. -/
theorem below {Ψ Ψ' : ℝ → E} {B : ℝ → E →L[ℂ] E} {ρ β K : ℝ} (r0 : ρ < 0) (hB : ∀ s, 1 ≤ s → ‖B s‖ ≤ β) (h1 : ∀ s, 1 ≤ s → HasDerivAt Ψ (Ψ' s) s)
    (h2 : ∀ s, 1 ≤ s → HasDerivAt Ψ' (-(((ρ * s ^ 2 : ℝ) : ℂ) • Ψ s + B s (Ψ s))) s) (bd : ∀ s, 1 ≤ s → ‖Ψ s‖ ≤ K) : Tendsto Ψ atTop (𝓝 0) := by
  have β0 : 0 ≤ β := (norm_nonneg _).trans (hB 1 le_rfl)
  let a := 1 + (β + 1) / -ρ
  have a1 : 1 ≤ a := by have : 0 ≤ (β + 1) / -ρ := div_nonneg (by linarith) (by linarith)
                        simp only [a]; linarith
  refine fades (A := fun s x => ((ρ * s ^ 2 : ℝ) : ℂ) • x + B s x) (a := a) (c := 1) (K := K) (by linarith) one_pos (fun s hs => h1 s (a1.trans hs)) (fun s hs => h2 s (a1.trans hs)) (fun s hs => ?_) fun s hs => bd s (a1.trans hs)
  have s1 : 1 ≤ s := a1.trans hs
  have n := norm_nonneg (Ψ s)
  have t1 : (inner ℂ (Ψ s) (B s (Ψ s))).re ≤ β * ‖Ψ s‖ ^ 2 := by
    calc (inner ℂ (Ψ s) (B s (Ψ s))).re ≤ ‖inner ℂ (Ψ s) (B s (Ψ s))‖ := Complex.re_le_norm _
      _ ≤ ‖Ψ s‖ * ‖B s (Ψ s)‖ := norm_inner_le_norm _ _
      _ ≤ ‖Ψ s‖ * (β * ‖Ψ s‖) := mul_le_mul_of_nonneg_left (((B s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB s s1) n)) n
      _ = β * ‖Ψ s‖ ^ 2 := by ring
  have t2 : (inner ℂ (Ψ s) (((ρ * s ^ 2 : ℝ) : ℂ) • Ψ s)).re = ρ * s ^ 2 * ‖Ψ s‖ ^ 2 := by
    rw [inner_smul_right, Complex.re_ofReal_mul]; congr 1; exact inner_self_eq_norm_sq (𝕜 := ℂ) (Ψ s)
  have t3 : ρ * s ^ 2 + β ≤ -1 := by
    have : (β + 1) / -ρ ≤ s := by simp only [a] at hs; linarith
    rw [div_le_iff₀ (by linarith)] at this
    nlinarith [mul_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ s - 1)]
  have t4 : -1 ≤ -(1 / s ^ 2) := by
    have : 1 / s ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ s1
    linarith
  rw [inner_add_right, Complex.add_re, t2]
  nlinarith [mul_nonneg (sub_nonneg.mpr (t3.trans t4)) (sq_nonneg ‖Ψ s‖)]

#print axioms bends
#print axioms fades
#print axioms below
end Fade
