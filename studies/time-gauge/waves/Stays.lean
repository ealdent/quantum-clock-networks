import Settle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- The constraint for contents whose energies have no upper limit, as
   gravitational waves have. No operator appears: only states and what the
   energies make of them. -/
namespace Stays
open Filter Topology Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The size of a state, of its rate, and its energy N, taken together. -/
noncomputable def total (x y : ℝ → F) (N : ℝ → ℝ) (s : ℝ) : ℝ := ‖y s‖ ^ 2 + ‖x s‖ ^ 2 + N s

/-- **An error cannot grow by more than the disturbances add up to.** The state x
    obeys the constraint x' = ω y, y' = -ω (x + z + r), where z is what the energies
    make of x and r is a disturbance. The energy N = ⟨x, z⟩ falls apart from
    the change of x, up to ℓ ‖x‖². Nothing bounds z itself. -/
theorem stays {x y z r : ℝ → F} {N ω ε₁ ε₂ ℓ L R : ℝ → ℝ} {N' : ℝ → ℝ} {a t : ℝ} (at' : a ≤ t)
    (ω0 : ∀ s ∈ Set.Icc a t, 0 ≤ ω s) (hx : ∀ s ∈ Set.Icc a t, HasDerivAt x ((ω s : ℂ) • y s) s)
    (hy : ∀ s ∈ Set.Icc a t, HasDerivAt y (-((ω s : ℂ) • (x s + z s + r s))) s)
    (hN : ∀ s ∈ Set.Icc a t, HasDerivAt N (N' s) s) (fall : ∀ s ∈ Set.Icc a t, N' s ≤ 2 * ω s * (inner ℂ (y s) (z s)).re + ℓ s * ‖x s‖ ^ 2)
    (low : ∀ s ∈ Set.Icc a t, -(1 / 2) * ‖x s‖ ^ 2 ≤ N s) (hr : ∀ s ∈ Set.Icc a t, ‖r s‖ ≤ ε₁ s * ‖x s‖ + ε₂ s)
    (e1 : ∀ s ∈ Set.Icc a t, 0 ≤ ε₁ s) (e2 : ∀ s ∈ Set.Icc a t, 0 ≤ ε₂ s) (l0 : ∀ s ∈ Set.Icc a t, 0 ≤ ℓ s)
    (hL : ∀ s ∈ Set.Icc a t, HasDerivAt L (2 * ω s * ε₁ s + ℓ s) s) (hR : ∀ s ∈ Set.Icc a t, HasDerivAt R (ω s * ε₂ s) s) :
    Real.sqrt (total x y N t) ≤ Real.exp (L t - L a) * (Real.sqrt (total x y N a) + (R t - R a)) := by
  have ne : (Set.Icc a t).Nonempty := ⟨a, le_rfl, at'⟩
  -- the total bounds both sizes
  have T1 : ∀ s ∈ Set.Icc a t, ‖y s‖ ^ 2 + 1 / 2 * ‖x s‖ ^ 2 ≤ total x y N s := fun s h => by have := low s h; simp only [total]; linarith
  have T0 : ∀ s ∈ Set.Icc a t, 0 ≤ total x y N s := fun s h => le_trans (by positivity) (T1 s h)
  let T' : ℝ → ℝ := fun s => 2 * (inner ℂ (y s) (-((ω s : ℂ) • (x s + z s + r s)))).re + 2 * (inner ℂ (x s) ((ω s : ℂ) • y s)).re + N' s
  have dT : ∀ s ∈ Set.Icc a t, HasDerivAt (total x y N) (T' s) s := fun s h => by
    have n : ∀ {u : ℝ → F} {u' : F}, HasDerivAt u u' s → HasDerivAt (fun s => ‖u s‖ ^ 2) (2 * (inner ℂ (u s) u').re) s := fun {u u'} hu => by
      have h1 := hu.inner ℂ hu
      have h2 := reCLM.hasFDerivAt.comp_hasDerivAt s h1
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp only [Function.comp, reCLM_apply]
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) (u s)).symm
      · rw [reCLM_apply, add_re, ← inner_conj_symm u' (u s), conj_re]; ring
    exact ((n (hy s h)).add (n (hx s h))).add (hN s h)
  -- how fast the total can grow
  have rate : ∀ s ∈ Set.Icc a t, T' s ≤ 2 * (2 * ω s * ε₁ s + ℓ s) * total x y N s + 2 * ω s * ε₂ s * Real.sqrt (total x y N s) := fun s h => by
    have w0 := ω0 s h
    have a1 := e1 s h
    have a2 := e2 s h
    set Q := total x y N s with hQ
    have Q0 : 0 ≤ Q := T0 s h
    have q1 := T1 s h
    set q := Real.sqrt Q with hq
    have qq : q * q = Q := Real.mul_self_sqrt Q0
    have q0 : 0 ≤ q := Real.sqrt_nonneg _
    have ny : ‖y s‖ ≤ q := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x s‖])
    have nx : ‖x s‖ ≤ 2 * q := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith [sq_nonneg ‖y s‖]
    have c1 : (inner ℂ (x s) ((ω s : ℂ) • y s)).re = ω s * (inner ℂ (y s) (x s)).re := by
      rw [inner_smul_right, re_ofReal_mul, ← inner_conj_symm (y s) (x s), conj_re]
    have c2 : (inner ℂ (y s) (-((ω s : ℂ) • (x s + z s + r s)))).re = -(ω s * ((inner ℂ (y s) (x s)).re + (inner ℂ (y s) (z s)).re + (inner ℂ (y s) (r s)).re)) := by
      rw [inner_neg_right, inner_smul_right, neg_re, re_ofReal_mul, inner_add_right, inner_add_right, add_re, add_re]
    have c3 : -(inner ℂ (y s) (r s)).re ≤ q * (ε₁ s * (2 * q) + ε₂ s) := by
      refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
      exact mul_le_mul ny ((hr s h).trans (by gcongr)) (norm_nonneg _) q0
    have c4 : ℓ s * ‖x s‖ ^ 2 ≤ ℓ s * (2 * Q) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖y s‖]) (l0 s h)
    have c5 := mul_le_mul_of_nonneg_left c3 (by linarith : 0 ≤ 2 * ω s)
    have f := fall s h
    simp only [T']
    rw [c1, c2]
    calc _ ≤ 2 * ω s * -(inner ℂ (y s) (r s)).re + ℓ s * ‖x s‖ ^ 2 := by linarith
      _ ≤ 2 * ω s * (q * (ε₁ s * (2 * q) + ε₂ s)) + ℓ s * (2 * Q) := add_le_add c5 c4
      _ = _ := by rw [← qq]; ring
  -- the same for the root, first with a little more room
  have room : ∀ η : ℝ, 0 < η → Real.sqrt (total x y N t) ≤ Real.exp (L t - L a) * (Real.sqrt (total x y N a + η ^ 2) + (R t - R a)) := fun η η0 => by
    let g : ℝ → ℝ := fun s => Real.sqrt (total x y N s + η ^ 2)
    have g0 : ∀ s ∈ Set.Icc a t, 0 < g s := fun s h => Real.sqrt_pos.mpr (by have := T0 s h; positivity)
    have dg : ∀ s ∈ Set.Icc a t, HasDerivAt g (T' s / (2 * g s)) s := fun s h =>
      ((dT s h).add_const (η ^ 2)).sqrt (by have := T0 s h; positivity)
    have gr : ∀ s ∈ Set.Icc a t, T' s / (2 * g s) ≤ (2 * ω s * ε₁ s + ℓ s) * g s + ω s * ε₂ s := fun s h => by
      have := g0 s h
      have gg : g s * g s = total x y N s + η ^ 2 := Real.mul_self_sqrt (by have := T0 s h; positivity)
      have le : Real.sqrt (total x y N s) ≤ g s := Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
      have k1 : 0 ≤ 2 * ω s * ε₁ s + ℓ s := by have := ω0 s h; have := e1 s h; have := l0 s h; positivity
      have k2 : 0 ≤ ω s * ε₂ s := mul_nonneg (ω0 s h) (e2 s h)
      rw [div_le_iff₀ (by positivity)]
      refine (rate s h).trans ?_
      have m1 := mul_le_mul_of_nonneg_left (show total x y N s ≤ g s * g s by rw [gg]; linarith [sq_nonneg η]) k1
      have m2 := mul_le_mul_of_nonneg_left le k2
      linarith
    have mL : ∀ s ∈ Set.Icc a t, L a ≤ L s := fun s h => by
      have := monotoneOn_of_deriv_nonneg (convex_Icc a t) (fun s h => (hL s h).continuousAt.continuousWithinAt) (fun s h => (hL s (interior_subset h)).differentiableAt.differentiableWithinAt)
        (fun s h => by
          have h' := interior_subset h
          rw [(hL s h').deriv]
          have := ω0 s h'; have := e1 s h'; have := l0 s h'; positivity)
      exact this ⟨le_rfl, at'⟩ h h.1
    have anti : AntitoneOn (fun s => Real.exp (-(L s - L a)) * g s - (R s - R a)) (Set.Icc a t) := by
      have d : ∀ s ∈ Set.Icc a t, HasDerivAt (fun s => Real.exp (-(L s - L a)) * g s - (R s - R a))
          (Real.exp (-(L s - L a)) * -(2 * ω s * ε₁ s + ℓ s) * g s + Real.exp (-(L s - L a)) * (T' s / (2 * g s)) - ω s * ε₂ s) s := fun s h =>
        ((((hL s h).sub_const (L a)).neg.exp).mul (dg s h)).sub ((hR s h).sub_const (R a))
      refine antitoneOn_of_deriv_nonpos (convex_Icc a t) (fun s h => (d s h).continuousAt.continuousWithinAt) (fun s h => (d s (interior_subset h)).differentiableAt.differentiableWithinAt) fun s h => ?_
      have h' := interior_subset h
      rw [(d s h').deriv]
      have x0 := Real.exp_pos (-(L s - L a))
      have x1 : Real.exp (-(L s - L a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mL s h'])
      have k2 : 0 ≤ ω s * ε₂ s := mul_nonneg (ω0 s h') (e2 s h')
      have m1 := mul_le_mul_of_nonneg_left (gr s h') x0.le
      have m2 := mul_le_mul_of_nonneg_right x1 k2
      linarith
    have := anti ⟨le_rfl, at'⟩ ⟨at', le_rfl⟩ at'
    simp only [sub_self, neg_zero, Real.exp_zero, one_mul, sub_zero] at this
    have mul := mul_le_mul_of_nonneg_left (show Real.exp (-(L t - L a)) * g t ≤ g a + (R t - R a) by linarith) (Real.exp_pos (L t - L a)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at mul
    exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg η])).trans mul
  have lim : Tendsto (fun η : ℝ => Real.exp (L t - L a) * (Real.sqrt (total x y N a + η ^ 2) + (R t - R a))) (𝓝[>] 0) (𝓝 (Real.exp (L t - L a) * (Real.sqrt (total x y N a) + (R t - R a)))) := by
    have : Continuous fun η : ℝ => Real.exp (L t - L a) * (Real.sqrt (total x y N a + η ^ 2) + (R t - R a)) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall room)

/-- What stays the same for two solutions, and changes only by the disturbance. -/
noncomputable def cross (X Y x y : ℝ → F) (s : ℝ) : ℂ := inner ℂ (X s) (y s) - inner ℂ (Y s) (x s)

/-- **The cross product of a solution x and a nearly solution X** changes only by
    what is missing, whatever the energies are. -/
theorem crossed {x y z r X Y Z P : ℝ → F} {ω s : ℝ} (hx : HasDerivAt x ((ω : ℂ) • y s) s) (hy : HasDerivAt y (-((ω : ℂ) • (x s + z s + r s))) s)
    (hX : HasDerivAt X ((ω : ℂ) • Y s) s) (hY : HasDerivAt Y (-((ω : ℂ) • (X s + Z s + P s))) s) (sym : inner ℂ (X s) (z s) = inner ℂ (Z s) (x s)) :
    HasDerivAt (cross X Y x y) ((ω : ℂ) * (inner ℂ (P s) (x s) - inner ℂ (X s) (r s))) s := by
  refine ((hX.inner ℂ hy).sub (hY.inner ℂ hx)).congr_deriv ?_
  rw [inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left, conj_ofReal,
    inner_add_right, inner_add_right, inner_add_left, inner_add_left, sym]
  ring

/-- A quantity settles if its changes add up to something finite. -/
theorem settles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {G e : ℝ → ℝ} {a g : ℝ}
    (hf : ∀ s, a ≤ s → HasDerivAt f (f' s) s) (hG : ∀ s, a ≤ s → HasDerivAt G (e s) s) (hg : ∀ s, a ≤ s → G s ≤ g) (h : ∀ s, a ≤ s → ‖f' s‖ ≤ e s) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨L, hL, -⟩ := Settle.settles (F := E × ℝ) (y := fun s => (f s, 1)) (y' := fun s => (f' s, 0)) (c := 1) (a := a) (g := g) (G := G) (e := e) zero_le_one
    (fun s hs => (hf s hs).prodMk (hasDerivAt_const s 1)) hG (fun s hs => (norm_nonneg _).trans (h s hs)) hg fun s hs => by
      have b := h s hs
      have n1 : ‖(f' s, (0 : ℝ))‖ = ‖f' s‖ := by rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      have n2 : 1 ≤ ‖(f s, (1 : ℝ))‖ := by rw [Prod.norm_mk, norm_one]; exact le_max_right _ _
      rw [n1, one_mul]
      exact b.trans (le_mul_of_one_le_right ((norm_nonneg _).trans b) n2)
  exact ⟨L.1, (continuous_fst.tendsto L).comp hL⟩

#print axioms stays
#print axioms crossed
#print axioms settles
end Stays
