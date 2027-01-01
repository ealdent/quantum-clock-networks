import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence

/- Matter in a universe with any further contents. The constraint is
     Ψ'' = -ω² (1 + K + b H) Ψ,
   written with a rate y as x' = ω y, y' = -ω (x + K x + b H x). H is the energy of
   the matter. K is anything that commutes with the matter: gravitational
   waves of any strength, with any interactions. -/
namespace Regardless
open Filter Topology Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The conserved weight of the constraint, taken with a quantity C of the matter.
    A growing universe counts with one sign and a shrinking one with the other. -/
noncomputable def weight (C : F →L[ℂ] F) (x y : ℝ → F) (s : ℝ) : ℂ := inner ℂ (x s) (C (y s)) - inner ℂ (y s) (C (x s))
/-- The same with equal signs. -/
noncomputable def both (C : F →L[ℂ] F) (x y : ℝ → F) (s : ℝ) : ℂ := inner ℂ (x s) (C (y s)) + inner ℂ (y s) (C (x s))
noncomputable def size (C : F →L[ℂ] F) (x : ℝ → F) (s : ℝ) : ℂ := inner ℂ (x s) (C (x s))
/-- The energy taken with C. Here κ is the energy of the other contents taken with C. -/
noncomputable def energy (C H : F →L[ℂ] F) (b : ℝ → ℝ) (κ : ℝ → ℂ) (x y : ℝ → F) (s : ℝ) : ℂ :=
  inner ℂ (y s) (C (y s)) + inner ℂ (x s) (C (x s)) + κ s + (b s : ℂ) * inner ℂ (x s) (C (H (x s)))

/-- The part for a growing universe (σ = 1) and the part for a shrinking one (σ = -1),
    with a small correction that dies out with b. -/
noncomputable def part (σ : ℝ) (C H : F →L[ℂ] F) (ν : ℝ) (b : ℝ → ℝ) (κ : ℝ → ℂ) (x y : ℝ → F) (s : ℝ) : ℂ :=
  (energy C H b κ x y s + ((ν * b s / 2 : ℝ) : ℂ) * size C x s) + (σ * I) * (weight C x y s + ((ν * b s / 4 : ℝ) : ℂ) * both C x y s)

/-- What disturbs the time: the energy κ of the other contents, its change k with the
    size of the universe, and terms that die out with b. -/
noncomputable def off (σ : ℝ) (C H : F →L[ℂ] F) (ν ω b b' : ℝ) (κ k : ℂ) (x y : ℝ → F) (s : ℝ) : ℂ :=
  (((ν ^ 2 * (ω * b / 2) * (b / 4) : ℝ) : ℂ) * both C x y s + ((ν * b' / 2 : ℝ) : ℂ) * size C x s + k + (b' : ℂ) * inner ℂ (x s) (C (H (x s)))) +
  (σ * I) * (((ν * b' / 4 : ℝ) : ℂ) * both C x y s - ((2 * ν * (ω * b / 2) : ℝ) : ℂ) * (κ + (b : ℂ) * inner ℂ (x s) (C (H (x s)))) - ((ν ^ 2 * (ω * b / 2) * b : ℝ) : ℂ) * size C x s)

theorem along (C : F →L[ℂ] F) {x : ℝ → F} {v : F} {s : ℝ} (d : HasDerivAt x v s) : HasDerivAt (fun s => C (x s)) (C v) s :=
  (C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s d

/-- **Whatever else the universe contains, its matter has one time.** Let C change the energy
    of the matter by ν. The growing part of C turns with exp(iντ), the shrinking
    part with exp(-iντ), and τ' = ωb/2 does not depend on the state. What is
    left over is written out, and nothing is neglected. -/
theorem law {C H : F →L[ℂ] F} {ν : ℝ} {ω b : ℝ → ℝ} {κ : ℝ → ℂ} {x y : ℝ → F} {s b' : ℝ} {k : ℂ} {L : F} (σ : ℝ) (hσ : σ ^ 2 = 1)
    (hx : HasDerivAt x ((ω s : ℂ) • y s) s) (hy : HasDerivAt y (-((ω s : ℂ) • (x s + L + (b s : ℂ) • H (x s)))) s) (hb : HasDerivAt b b' s)
    (sym : ∀ x y, inner ℂ (H x) y = inner ℂ x (H y)) (e : ∀ x, H (C x) - C (H x) = (ν : ℂ) • C x)
    (at1 : κ s = inner ℂ (x s) (C L)) (at2 : inner ℂ L (C (x s)) = inner ℂ (x s) (C L))
    (hκ : HasDerivAt κ ((ω s : ℂ) * (inner ℂ (y s) (C L) + inner ℂ L (C (y s))) + k) s) :
    HasDerivAt (part σ C H ν b κ x y) (σ * I * ((ν * (ω s * b s / 2) : ℝ) : ℂ) * part σ C H ν b κ x y s + off σ C H ν (ω s) (b s) b' (κ s) k x y s) s := by
  have hb' := hb.ofReal_comp
  have dCx := along C hx
  have dCy := along C hy
  have dCH := along C (along H hx)
  have xy := hx.inner ℂ dCy
  have yx := hy.inner ℂ dCx
  have yy := hy.inner ℂ dCy
  have xx := hx.inner ℂ dCx
  have xH := hx.inner ℂ dCH
  have c1 : HasDerivAt (fun s => ((ν * b s / 2 : ℝ) : ℂ)) ((ν * b' / 2 : ℝ) : ℂ) s := ((hb.const_mul ν).div_const 2).ofReal_comp
  have c2 : HasDerivAt (fun s => ((ν * b s / 4 : ℝ) : ℂ)) ((ν * b' / 4 : ℝ) : ℂ) s := ((hb.const_mul ν).div_const 4).ofReal_comp
  have T := (((yy.add xx).add hκ).add (hb'.mul xH)).add (c1.mul xx)
  have D := (xy.sub yx).add (c2.mul (xy.add yx))
  have h1 : inner ℂ (H (x s)) (C (x s)) = inner ℂ (x s) (C (H (x s))) + ν * inner ℂ (x s) (C (x s)) := by
    rw [sym, ← inner_smul_right, ← inner_add_right, ← e]; congr 1; abel
  have h2 : inner ℂ (H (x s)) (C (y s)) = inner ℂ (x s) (C (H (y s))) + ν * inner ℂ (x s) (C (y s)) := by
    rw [sym, ← inner_smul_right, ← inner_add_right, ← e]; congr 1; abel
  have q : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have i2 : I ^ 2 = -1 := I_sq
  refine (T.add (D.const_mul ((σ : ℂ) * I))).congr_deriv ?_
  simp only [part, off, energy, weight, both, size, Pi.add_apply, at1, map_neg, map_smul, map_add, inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, inner_add_right, inner_add_left, conj_ofReal, at2, h1, h2]
  push_cast
  linear_combination (-(ν * (ω s * b s / 2) * (inner ℂ (x s) (C (y s)) - inner ℂ (y s) (C (x s)) + ν * b s / 4 * (inner ℂ (x s) (C (y s)) + inner ℂ (y s) (C (x s))))) * (σ : ℂ) ^ 2 : ℂ) * i2 +
    (ν * (ω s * b s / 2) * (inner ℂ (x s) (C (y s)) - inner ℂ (y s) (C (x s)) + ν * b s / 4 * (inner ℂ (x s) (C (y s)) + inner ℂ (y s) (C (x s)))) : ℂ) * q

/-- **What the two parts are.** The part σ is the mean of C in the state (x + σ i y)/2, which is
    all of a universe that grows with the energy of empty space for σ = 1 and that shrinks
    for σ = -1. The energies of the other contents and of the matter are counted with it. -/
theorem split {C H : F →L[ℂ] F} {b : ℝ → ℝ} {κ : ℝ → ℂ} {x y : ℝ → F} (s : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    energy C H b κ x y s + σ * I * weight C x y s =
      4 * inner ℂ ((1 / 2 : ℂ) • (x s + (σ * I) • y s)) (C ((1 / 2 : ℂ) • (x s + (σ * I) • y s))) + κ s + b s * inner ℂ (x s) (C (H (x s))) := by
  have q : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have i2 : I ^ 2 = -1 := I_sq
  have h2 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, conj_ofReal]
  simp only [energy, weight, map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, map_mul, conj_I, conj_ofReal, h2]
  linear_combination ((σ : ℂ) ^ 2 * inner ℂ (y s) (C (y s))) * i2 - inner ℂ (y s) (C (y s)) * q

/-- What disturbs the time, in terms of bounds. -/
theorem off_le {C H : F →L[ℂ] F} {ν ω b b' σ X : ℝ} {κ k : ℂ} {x y : ℝ → F} {s : ℝ} (hσ : |σ| = 1) (ω0 : 0 ≤ ω) (b0 : 0 ≤ b) (hx : ‖x s‖ ≤ X) (hy : ‖y s‖ ≤ X) :
    ‖off σ C H ν ω b b' κ k x y s‖ ≤ ‖k‖ + 2 * |ν| * (ω * b / 2) * ‖κ‖ + ‖C‖ * X ^ 2 * (|b'| * (|ν| + ‖H‖) + ω * b / 2 * b * (2 * |ν| * ‖H‖ + 3 / 2 * ν ^ 2)) := by
  have X0 : 0 ≤ X := (norm_nonneg _).trans hx
  have pair : ∀ u v : F, ‖u‖ ≤ X → ‖v‖ ≤ X → ‖inner ℂ u (C v)‖ ≤ ‖C‖ * X ^ 2 := fun u v hu hv => by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖u‖ * ‖C v‖ ≤ X * (‖C‖ * X) := mul_le_mul hu ((C.le_opNorm v).trans (by gcongr)) (norm_nonneg _) X0
      _ = _ := by ring
  have n1 : ‖size C x s‖ ≤ ‖C‖ * X ^ 2 := pair _ _ hx hx
  have n2 : ‖both C x y s‖ ≤ 2 * (‖C‖ * X ^ 2) := (norm_add_le _ _).trans (by linarith [pair _ _ hx hy, pair _ _ hy hx])
  have n3 : ‖inner ℂ (x s) (C (H (x s)))‖ ≤ ‖C‖ * X ^ 2 * ‖H‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖x s‖ * ‖C (H (x s))‖ ≤ X * (‖C‖ * (‖H‖ * X)) := mul_le_mul hx ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((H.le_opNorm _).trans (by gcongr)) (norm_nonneg _))) (norm_nonneg _) X0
      _ = _ := by ring
  set t := ω * b / 2 with ht
  have t0 : 0 ≤ t := by positivity
  have r : ∀ (a : ℝ) (v : ℂ), ‖((a : ℝ) : ℂ) * v‖ = |a| * ‖v‖ := fun a v => by rw [norm_mul, norm_real, Real.norm_eq_abs]
  have s1 : ‖(σ : ℂ) * I‖ = 1 := by rw [norm_mul, norm_I, norm_real, Real.norm_eq_abs, hσ, mul_one]
  have a1 : |ν ^ 2 * t * (b / 4)| = ν ^ 2 * t * (b / 4) := abs_of_nonneg (by positivity)
  have a2 : |ν * b' / 2| = |ν| * |b'| / 2 := by rw [abs_div, abs_mul]; norm_num
  have a3 : |ν * b' / 4| = |ν| * |b'| / 4 := by rw [abs_div, abs_mul]; norm_num
  have a4 : |2 * ν * t| = 2 * |ν| * t := by rw [abs_mul, abs_mul, abs_of_nonneg t0]; norm_num
  have a5 : |ν ^ 2 * t * b| = ν ^ 2 * t * b := abs_of_nonneg (by positivity)
  have e1 : ‖((ν ^ 2 * t * (b / 4) : ℝ) : ℂ) * both C x y s + ((ν * b' / 2 : ℝ) : ℂ) * size C x s + k + (b' : ℂ) * inner ℂ (x s) (C (H (x s)))‖ ≤
      ν ^ 2 * t * (b / 4) * (2 * (‖C‖ * X ^ 2)) + |ν| * |b'| / 2 * (‖C‖ * X ^ 2) + ‖k‖ + |b'| * (‖C‖ * X ^ 2 * ‖H‖) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)) ?_)
    · rw [r, a1]; gcongr
    · rw [r, a2]; gcongr
    · rw [r]; gcongr
  have e2 : ‖((ν * b' / 4 : ℝ) : ℂ) * both C x y s - ((2 * ν * t : ℝ) : ℂ) * (κ + (b : ℂ) * inner ℂ (x s) (C (H (x s)))) - ((ν ^ 2 * t * b : ℝ) : ℂ) * size C x s‖ ≤
      |ν| * |b'| / 4 * (2 * (‖C‖ * X ^ 2)) + 2 * |ν| * t * (‖κ‖ + b * (‖C‖ * X ^ 2 * ‖H‖)) + ν ^ 2 * t * b * (‖C‖ * X ^ 2) := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [r, a3]; gcongr
    · rw [r, a4]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) (by positivity)
      rw [r, abs_of_nonneg b0]; gcongr
    · rw [r, a5]; gcongr
  rw [off]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, s1, one_mul]
  refine (add_le_add e1 e2).trans (le_of_eq ?_)
  ring

/-- A quantity cannot change by more than its bound for the change adds up to. -/
theorem slide {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {G G' : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (cf : ContinuousOn f (Set.Icc a b)) (cG : ContinuousOn G (Set.Icc a b)) (df : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f' s) s) (dG : ∀ s ∈ Set.Ioo a b, HasDerivAt G (G' s) s)
    (h : ∀ s ∈ Set.Ioo a b, ‖f' s‖ ≤ G' s) : ‖f b - f a‖ ≤ G b - G a := by
  rcases ab.eq_or_lt with rfl | lt
  · simp
  have room : ∀ c ∈ Set.Ioo a b, ‖f b - f c‖ ≤ G b - G c := fun c hc => by
    have sub : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hc.1.le
    have m := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun s => f s - f c) (f' := f') (a := c) (b := b) (B := fun s => G s - G c) (B' := G')
      ((cf.mono sub).sub continuousOn_const) (fun s hs => ((df s ⟨hc.1.trans_le hs.1, hs.2⟩).sub_const (f c)).hasDerivWithinAt) (by simp)
      ((cG.mono sub).sub continuousOn_const) (fun s hs => ((dG s ⟨hc.1.trans_le hs.1, hs.2⟩).sub_const (G c)).hasDerivWithinAt) (fun s hs => h s ⟨hc.1.trans_le hs.1, hs.2⟩)
    exact m ⟨hc.2.le, le_rfl⟩
  have la : 𝓝[Set.Ioo a b] a ≤ 𝓝[Set.Icc a b] a := nhdsWithin_mono _ Set.Ioo_subset_Icc_self
  have := left_nhdsWithin_Ioo_neBot lt
  have t1 : Tendsto (fun c => ‖f b - f c‖) (𝓝[Set.Ioo a b] a) (𝓝 ‖f b - f a‖) := (tendsto_const_nhds.sub ((cf a ⟨le_rfl, ab⟩).mono_left la)).norm
  have t2 : Tendsto (fun c => G b - G c) (𝓝[Set.Ioo a b] a) (𝓝 (G b - G a)) := tendsto_const_nhds.sub ((cG a ⟨le_rfl, ab⟩).mono_left la)
  exact le_of_tendsto_of_tendsto t1 t2 (eventually_nhdsWithin_of_forall room)

/-- What holds between two neighbouring entries holds between any two sizes. -/
theorem link {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {G : ℝ → ℝ} {S : ℕ → ℝ}
    (h : ∀ n, ∀ a b, S n ≤ a → a ≤ b → b ≤ S (n + 1) → ‖f b - f a‖ ≤ G b - G a) (N : ℕ) : ∀ a b, S 0 ≤ a → a ≤ b → b ≤ S N → ‖f b - f a‖ ≤ G b - G a := by
  induction N with
  | zero => intro a b h1 h2 h3; rw [le_antisymm h2 (h3.trans h1)]; simp
  | succ n ih =>
    intro a b h1 h2 h3
    rcases le_total b (S n) with l | l
    · exact ih a b h1 h2 l
    · rcases le_total (S n) a with l' | l'
      · exact h n a b l' h2 h3
      · have u := ih a (S n) h1 l' le_rfl
        have v := h n (S n) b le_rfl l h3
        calc ‖f b - f a‖ = ‖(f b - f (S n)) + (f (S n) - f a)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖f b - f (S n)‖ + ‖f (S n) - f a‖ := norm_add_le _ _
          _ ≤ _ := by linarith

/-- If the bound stays finite, the quantity settles. -/
theorem limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℝ → E} {G : ℝ → ℝ} {a M : ℝ} (h : ∀ s t, a ≤ s → s ≤ t → ‖f t - f s‖ ≤ G t - G s) (hM : ∀ s, a ≤ s → G s ≤ M) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ s, a ≤ s → ‖f s - L‖ ≤ M - G s := by
  have c : Cauchy (map f atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨map_neBot, fun ε ε0 => ?_⟩
    have ne : (G '' Set.Ici a).Nonempty := ⟨_, a, Set.mem_Ici.mpr le_rfl, rfl⟩
    have bd : BddAbove (G '' Set.Ici a) := ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM s hs⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup (G '' Set.Ici a)) (by positivity : 0 < ε / 4))
    refine ⟨f '' Set.Ici s, image_mem_map (mem_atTop s), ?_⟩
    have near : ∀ t, s ≤ t → ‖f t - f s‖ < ε / 4 := fun t ht => by
      have : G t ≤ sSup (G '' Set.Ici a) := le_csSup bd ⟨t, (Set.mem_Ici.mp hs).trans ht, rfl⟩
      linarith [h s t hs ht]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [dist_eq_norm, show f t - f u = (f t - f s) - (f u - f s) by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith [near t ht, near u hu])
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp c
  refine ⟨L, hL, fun s hs => ?_⟩
  have t : Tendsto (fun t => ‖f s - f t‖) atTop (𝓝 ‖f s - L‖) := (tendsto_const_nhds.sub hL).norm
  refine le_of_tendsto t ((eventually_ge_atTop s).mono fun t ht => ?_)
  rw [norm_sub_rev]
  linarith [h s t hs ht, hM t (hs.trans ht)]

#print axioms law
#print axioms split
#print axioms off_le
#print axioms slide
#print axioms limit
end Regardless
