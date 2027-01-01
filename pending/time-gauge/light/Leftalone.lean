import Allmatter
import Enoughstates
import Eachpart
import Inquanta

/- **If light leaves a state of the matter alone, the matter can stay in it for ever.** This is the reverse of `Allmatter` and `Mattermoves`. Let light leave the state `x` of the matter alone: the energy `h` of the matter, what the matter does when it takes a quantum out of the wave (`g`), and what it does when it gives one back only multiply `x` by numbers. Then the states "matter in `x`, light in any state" are kept by the law of the whole (`stays`). In such a state every quantity of the matter is independent of everything about the light (`apart`), and what it shows never changes, also in every part of the state that is of this kind (`still`). In a box there are such states that never change, with arbitrarily high energy (`high`). All of this is put together in `left_alone`. -/
namespace Leftalone
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves)
open Stored (only only_inner only_at same at_add at_smul)
open Waveclocks (Field energy beside beside_at law)
open Truelight (glow)
open Atomlight (law_at)
open Populated (shown)
open Allmatter (Alone ask ask_apply ask_sym ask_small ask_inner)

section matter
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The matter in the state `x` is certainly in the state `x`. -/
theorem ask_self {x : W} (x1 : ‖x‖ = 1) : ask x x = x := by rw [ask_apply, inner_self_eq_norm_sq_to_K, x1]; simp

/-- To ask twice is to ask once. -/
theorem ask_twice {x : W} (x1 : ‖x‖ = 1) (w : W) : ask x (ask x w) = ask x w := by rw [ask_apply x w, map_smul, ask_self x1]

/-- Between two questions for the state `x`, a quantity `B` shows its value in `x`. -/
theorem ask_between {x : W} (B : W →L[ℂ] W) (w : W) : ask x (B (ask x w)) = ⟪x, B x⟫_ℂ • ask x w := by
  rw [ask_apply x w, map_smul, map_smul, ask_apply, smul_smul, smul_smul, mul_comm]

/-- A law that only turns the state `x` can be exchanged with the question for `x`. -/
theorem ask_law {x : W} (x1 : ‖x‖ = 1) (T : W ≃ₗᵢ[ℂ] W) {c : ℂ} (hT : T.symm x = c • x) (w : W) : ask x (T w) = T (ask x w) := by
  have c1 : ‖c‖ = 1 := by
    have n := congrArg norm hT
    rwa [LinearIsometryEquiv.norm_map, norm_smul, x1, mul_one, eq_comm] at n
  have cc : conj c * c = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, c1]; simp
  have Tx : T x = conj c • x := by
    have e : T (c • x) = x := by rw [← hT, LinearIsometryEquiv.apply_symm_apply]
    rw [map_smul] at e
    calc T x = (conj c * c) • T x := by rw [cc, one_smul]
      _ = conj c • x := by rw [mul_smul, e]
  rw [ask_apply, ask_apply, map_smul, Tx, smul_smul, ← LinearIsometryEquiv.inner_map_map T.symm, LinearIsometryEquiv.symm_apply_apply, hT, inner_smul_left, mul_comm]

variable [CompleteSpace W]

/-- If `B` and its reverse only multiply `x` by numbers, these numbers are mirror images of each other. -/
theorem mirror {x : W} (x0 : x ≠ 0) {B : W →L[ℂ] W} {b b' : ℂ} (hB : B x = b • x) (hB' : adjoint B x = b' • x) : b' = conj b := by
  have e : ⟪adjoint B x, x⟫_ℂ = ⟪x, B x⟫_ℂ := adjoint_inner_left B x x
  rw [hB, hB', inner_smul_left, inner_smul_right] at e
  have ne : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr x0
  have := mul_right_cancel₀ ne e
  rw [← this, Complex.conj_conj]

/-- An operator that only multiplies `x` by a number, as its reverse does, can be exchanged with the question for `x`. -/
theorem ask_with {x : W} {B : W →L[ℂ] W} {b : ℂ} (hB : B x = b • x) (hB' : adjoint B x = conj b • x) (w : W) : ask x (B w) = B (ask x w) := by
  rw [ask_apply, ask_apply, map_smul, hB, smul_smul, ← adjoint_inner_left, hB', inner_smul_left, Complex.conj_conj, mul_comm]

omit [CompleteSpace W] in
/-- **A law of the matter with the energy `h` only turns a state that `h` only multiplies by a number.** -/
theorem turns {R : ℝ → W ≃ₗᵢ[ℂ] W} {h : W →L[ℂ] W} (group : ∀ s t w, R (s + t) w = R s (R t w)) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) {x : W} {a : ℂ} (hx : h x = a • x) (t : ℝ) :
    (R t).symm x = Complex.exp (Complex.I * a * t) • x := by
  have zero : (R 0).symm x = x := by
    have e : R 0 (R 0 x) = R 0 x := by rw [← group, add_zero]
    rw [← (R 0).injective e, LinearIsometryEquiv.symm_apply_apply, (R 0).injective e]
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I * a * t)) • (R t).symm x) 0 t := fun t => by
    have e1 : HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I * a * (t : ℂ)))) (Complex.exp (-(Complex.I * a * t)) * -(Complex.I * a * 1)) t :=
      (((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * a)).neg.cexp).comp_ofReal
    refine (e1.smul (hh x t)).congr_deriv ?_
    rw [hx, map_smul]
    module
  have c := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul, zero] at c
  have back : (R t).symm x = Complex.exp (Complex.I * a * t) • Complex.exp (-(Complex.I * a * t)) • (R t).symm x := by rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  exact back.trans (by rw [c])

end matter

section field
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {f : κ → ℝ} {k : κ} {N : κ → ℕ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {h g : W →L[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {x : W}

/-- The matter is in the state `x`, whatever the light does: at every pattern of quanta the state of the matter is a multiple of `x`. -/
def Inside (x : W) (Φ : Field κ W) : Prop := beside (ask x) Φ = Φ

omit [Countable κ] [CompleteSpace W] in
theorem Inside.smul {Φ : Field κ W} (hΦ : Inside x Φ) (c : ℂ) : Inside x (c • Φ) := by rw [Inside, map_smul, hΦ]

omit [Countable κ] [CompleteSpace W] in
/-- The part of a state in which the matter is in `x`. -/
theorem inside_ask (x1 : ‖x‖ = 1) (Φ : Field κ W) : Inside x (beside (ask x) Φ) := same fun n => by rw [beside_at, beside_at, ask_twice x1]

omit [CompleteSpace W] in
/-- The law of the waves with the matter beside them keeps the question for `x`, if the law of the matter only turns `x`. -/
theorem free (x1 : ‖x‖ = 1) (hR : ∀ t, ∃ c : ℂ, (R t).symm x = c • x) (t : ℝ) (Φ : Field κ W) : beside (ask x) (law f R t Φ) = law f R t (beside (ask x) Φ) := same fun n => by
  obtain ⟨c, hc⟩ := hR t
  rw [beside_at, law_at, law_at, beside_at, map_smul, ask_law x1 (R t) hc]

/-- The interaction keeps the question for `x`, if light leaves `x` alone. -/
theorem added {b : ℂ} (gx : g x = b • x) (gx' : adjoint g x = conj b • x) (Φ : Field κ W) : beside (ask x) (glow (fun _ => g) N {k} Φ) = glow (fun _ => g) N {k} (beside (ask x) Φ) := same fun n => by
  have gx'' : adjoint (adjoint g) x = conj (conj b) • x := by rw [adjoint_adjoint, Complex.conj_conj, gx]
  rw [beside_at, Inquanta.glow_at, Inquanta.glow_at, beside_at, beside_at, map_add, map_smul, map_smul, ask_with gx gx', ask_with gx' gx'']

/-- **The matter stays in the state that light leaves alone.** The law of the whole can be exchanged with the question whether the matter is in `x`. -/
theorem keeps (x1 : ‖x‖ = 1) (hR : ∀ t, ∃ c : ℂ, (R t).symm x = c • x) {b : ℂ} (gx : g x = b • x) (gx' : adjoint g x = conj b • x) (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (t : ℝ) (Φ : Field κ W) : U t (beside (ask x) Φ) = beside (ask x) (U t Φ) :=
  Eachpart.keeps hU (free x1 hR) (added gx gx') t Φ

/-- If the matter is in `x`, it is in `x` at all times. -/
theorem stays (x1 : ‖x‖ = 1) (hR : ∀ t, ∃ c : ℂ, (R t).symm x = c • x) {b : ℂ} (gx : g x = b • x) (gx' : adjoint g x = conj b • x) (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) {Φ : Field κ W} (hΦ : Inside x Φ) (t : ℝ) : Inside x (U t Φ) := by
  rw [Inside, ← keeps x1 hR gx gx' hU, hΦ]

omit [Countable κ] in
/-- **If the matter is in `x`, every quantity of the matter is independent of the light.** `B` is any quantity of the matter, and `X` is anything that can be exchanged with the question for `x`, for example anything that only acts on the light. Then the connection of `B` with `X` is the value of `B` in `x` times what `X` shows. -/
theorem apart {Φ : Field κ W} (hΦ : Inside x Φ) (B : W →L[ℂ] W) (X : Field κ W →L[ℂ] Field κ W) (com : ∀ v, X (beside (ask x) v) = beside (ask x) (X v)) : ⟪Φ, X (beside B Φ)⟫_ℂ = ⟪x, B x⟫_ℂ * ⟪Φ, X Φ⟫_ℂ := by
  have sym : adjoint (beside (κ := κ) (ask x)) = beside (ask x) := by rw [Atomlight.beside_star, ask_sym]
  have mid : beside (ask x) (beside B (beside (ask x) Φ)) = ⟪x, B x⟫_ℂ • Φ := by
    refine same fun n => ?_
    rw [beside_at, beside_at, beside_at, ask_between, at_smul, ← beside_at (κ := κ) (ask x) Φ n, hΦ]
  calc ⟪Φ, X (beside B Φ)⟫_ℂ = ⟪beside (ask x) Φ, X (beside B (beside (ask x) Φ))⟫_ℂ := by rw [hΦ]
    _ = ⟪Φ, X (beside (ask x) (beside B (beside (ask x) Φ)))⟫_ℂ := by rw [com, ← sym, adjoint_inner_right, sym]
    _ = ⟪x, B x⟫_ℂ * ⟪Φ, X Φ⟫_ℂ := by rw [mid, map_smul, inner_smul_right]

omit [Countable κ] in
/-- If the matter is in `x`, a quantity of the matter shows its value in `x` times the chance of the state. -/
theorem shows {Φ : Field κ W} (hΦ : Inside x Φ) (B : W →L[ℂ] W) : shown B Φ = (⟪x, B x⟫_ℂ).re * ‖Φ‖ ^ 2 := by
  have a := apart hΦ B 1 fun v => rfl
  rw [ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K] at a
  have e : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ) ^ 2).re = z.re * r ^ 2 := fun z r => by rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rw [shown, a]
  exact e _ _

/-- **What a quantity of the matter shows never changes**, in any state in which the matter is in the state that light leaves alone. This also holds for every part of a state that is of this kind, so that no history made of such parts has a change of the matter. -/
theorem still (x1 : ‖x‖ = 1) (hR : ∀ t, ∃ c : ℂ, (R t).symm x = c • x) {b : ℂ} (gx : g x = b • x) (gx' : adjoint g x = conj b • x) (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) {Φ : Field κ W} (hΦ : Inside x Φ) (B : W →L[ℂ] W) (t : ℝ) : shown B (U t Φ) = shown B Φ := by
  rw [shows (stays x1 hR gx gx' hU hΦ t), shows hΦ, LinearIsometryEquiv.norm_map]

omit [Countable κ] [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- An operator that takes a set into a closed space takes everything into it, if the set spans everything up to any error. -/
theorem into_closed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (C : V →L[ℂ] V) {S : Set V} {F : Submodule ℂ V} (closed : IsClosed (F : Set V)) (dense : (Submodule.span ℂ S).topologicalClosure = ⊤) (gen : ∀ v ∈ S, C v ∈ F) (v : V) : C v ∈ F := by
  have le : Submodule.span ℂ S ≤ F.comap (C : V →ₗ[ℂ] V) := Submodule.span_le.mpr fun y hy => gen y hy
  have hv : v ∈ closure ((Submodule.span ℂ S : Submodule ℂ V) : Set V) := by
    rw [← Submodule.topologicalClosure_coe, dense]
    trivial
  have m : C v ∈ closure (F : Set V) := map_mem_closure C.continuous hv fun y hy => le hy
  rwa [closed.closure_eq] at m

/-- **States that never change, of arbitrarily high energy, that an operator keeps.** The room is a box and the matter has finitely many independent states. `C` can be exchanged with the law of the whole, to use it twice is to use it once, and it keeps the matter state `x` at every pattern of quanta. Then there are states of length one that never change and that `C` keeps, with arbitrarily high energy. -/
theorem high_kept [FiniteDimensional ℂ W] [Nonempty κ] (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) {H : Field κ W →L[ℂ] Field κ W} (hU : Evolves (law f R) U fun _ => H)
    {C : Field κ W →L[ℂ] Field κ W} (keep : ∀ t v, U t (C v) = C (U t v)) (twice : ∀ v, C (C v) = C v) (x0 : x ≠ 0) (has : ∀ n : κ →₀ ℕ, C (only n x) = only n x) (E₀ : ℝ) :
    ∃ E : ℝ, E₀ ≤ E ∧ ∃ Φ : Field κ W, ‖Φ‖ = 1 ∧ C Φ = Φ ∧ ∀ t, U t Φ = turn (-E * t) • Φ := by
  classical
  by_contra no
  push_neg at no
  have dense := Enoughstates.enough cont group box hU
  have fin := Enoughstates.finite cont group box hU E₀
  have closed : IsClosed ((Submodule.span ℂ {v | ∃ E : ℝ, E ≤ E₀ ∧ ∀ t, U t v = turn (-E * t) • v} : Submodule ℂ (Field κ W)) : Set (Field κ W)) := Submodule.closed_of_finiteDimensional _
  have gen : ∀ v ∈ {v | ∃ E : ℝ, ∀ t, U t v = turn (-E * t) • v}, C v ∈ Submodule.span ℂ {v | ∃ E : ℝ, E ≤ E₀ ∧ ∀ t, U t v = turn (-E * t) • v} := fun v hv => by
    obtain ⟨E, hv⟩ := hv
    have rest : ∀ t, U t (C v) = turn (-E * t) • C v := fun t => by rw [keep, hv, map_smul]
    by_cases z : C v = 0
    · rw [z]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨E, ?_, rest⟩
      by_contra big
      push_neg at big
      obtain ⟨t, ht⟩ := no E big.le (((‖C v‖⁻¹ : ℝ) : ℂ) • C v) (Eachpart.unit_of z) (by rw [map_smul, twice])
      exact ht (by rw [map_smul, rest, smul_comm])
  have all := into_closed C closed dense gen
  obtain ⟨j⟩ := ‹Nonempty κ›
  have ind : LinearIndependent ℂ fun i : ℕ => (only (Finsupp.single j i) x : Field κ W) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i z => x0 ?_) fun a b ab => ?_
    · have e := only_at (Finsupp.single j i) x (Finsupp.single j i)
      rw [z, if_pos rfl] at e
      exact e.symm.trans (MeasureTheory.Measure.ae_count_iff.mp (MeasureTheory.Lp.coeFn_zero W 2 (MeasureTheory.Measure.count : MeasureTheory.Measure (κ →₀ ℕ))) _)
    · show ⟪only (Finsupp.single j a) x, only (Finsupp.single j b) x⟫_ℂ = 0
      rw [only_inner, only_at, if_neg fun e => ab (Finsupp.single_injective j e), inner_zero_right]
  have ind' : LinearIndependent ℂ fun i : ℕ => (⟨only (Finsupp.single j i) x, by rw [← has]; exact all _⟩ : Submodule.span ℂ {v | ∃ E : ℝ, E ≤ E₀ ∧ ∀ t, U t v = turn (-E * t) • v}) :=
    LinearIndependent.of_comp (Submodule.subtype _) ind
  exact not_finite_iff_infinite.mpr (inferInstanceAs (Infinite ℕ)) ind'.finite

/-- **There are states of arbitrarily high energy that never change and in which the matter is in the state that light leaves alone.** -/
theorem high [FiniteDimensional ℂ W] [Nonempty κ] (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) (x1 : ‖x‖ = 1) (hR : ∀ t, ∃ c : ℂ, (R t).symm x = c • x) {b : ℂ} (gx : g x = b • x) (gx' : adjoint g x = conj b • x)
    (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (E₀ : ℝ) : ∃ E : ℝ, E₀ ≤ E ∧ ∃ Φ : Field κ W, ‖Φ‖ = 1 ∧ Inside x Φ ∧ ∀ t, U t Φ = turn (-E * t) • Φ := by
  have x0 : x ≠ 0 := fun z => by rw [z, norm_zero] at x1; exact zero_ne_one x1
  exact high_kept cont group box hU (keeps x1 hR gx gx' hU) (fun v => inside_ask x1 v) x0 (fun n => by rw [Atomlight.beside_only, ask_self x1]) E₀

/-- **If light leaves a state of the matter alone, nothing has to happen.** The matter has finitely many independent states, its law has the energy `h`, the room is a box, and the matter does `g` when it takes a quantum out of the wave `k` and the reverse of `g` when it gives one back, at the strength of any number `N k` of quanta. Let light leave a state of the matter alone. Then there is such a state `x` of length one with these properties. If the matter is in `x`, it stays in `x` for ever, whatever the light does. What any quantity `B` of the matter shows then never changes. And there are states of length one that never change, with arbitrarily high energy, in which the matter is in `x`. -/
theorem left_alone [FiniteDimensional ℂ W] [Nonempty κ] (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite)
    (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (al : Alone h g) : ∃ x : W, ‖x‖ = 1 ∧ (∃ c : ℂ, h x = c • x) ∧ (∃ c : ℂ, g x = c • x) ∧ (∃ c : ℂ, adjoint g x = c • x) ∧
      (∀ Φ : Field κ W, Inside x Φ → ∀ t, Inside x (U t Φ)) ∧ (∀ Φ : Field κ W, Inside x Φ → ∀ (B : W →L[ℂ] W) (t : ℝ), shown B (U t Φ) = shown B Φ) ∧
      ∀ E₀ : ℝ, ∃ E : ℝ, E₀ ≤ E ∧ ∃ Φ : Field κ W, ‖Φ‖ = 1 ∧ Inside x Φ ∧ ∀ t, U t Φ = turn (-E * t) • Φ := by
  obtain ⟨y, y0, ⟨a, hy⟩, ⟨b, gy⟩, ⟨b', gy'⟩⟩ := al
  have e := mirror y0 gy gy'
  rw [e] at gy'
  have x1 := Eachpart.unit_of y0
  have hx : h (((‖y‖⁻¹ : ℝ) : ℂ) • y) = a • ((‖y‖⁻¹ : ℝ) : ℂ) • y := by rw [map_smul, hy, smul_comm]
  have gx : g (((‖y‖⁻¹ : ℝ) : ℂ) • y) = b • ((‖y‖⁻¹ : ℝ) : ℂ) • y := by rw [map_smul, gy, smul_comm]
  have gx' : adjoint g (((‖y‖⁻¹ : ℝ) : ℂ) • y) = conj b • ((‖y‖⁻¹ : ℝ) : ℂ) • y := by rw [map_smul, gy', smul_comm]
  have hR : ∀ t, ∃ c : ℂ, (R t).symm (((‖y‖⁻¹ : ℝ) : ℂ) • y) = c • ((‖y‖⁻¹ : ℝ) : ℂ) • y := fun t => ⟨_, turns group hh hx t⟩
  exact ⟨_, x1, ⟨a, hx⟩, ⟨b, gx⟩, ⟨_, gx'⟩, fun Φ hΦ t => stays x1 hR gx gx' hU hΦ t, fun Φ hΦ B t => still x1 hR gx gx' hU hΦ B t, fun E₀ => high cont group box x1 hR gx gx' hU E₀⟩

end field

#print axioms ask_self
#print axioms ask_twice
#print axioms ask_between
#print axioms ask_law
#print axioms mirror
#print axioms ask_with
#print axioms turns
#print axioms Inside.smul
#print axioms inside_ask
#print axioms free
#print axioms added
#print axioms keeps
#print axioms stays
#print axioms apart
#print axioms shows
#print axioms still
#print axioms into_closed
#print axioms high_kept
#print axioms high
#print axioms left_alone
end Leftalone
