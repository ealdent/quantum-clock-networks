import Evolve
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/- Moving a state to the right by a real amount damps its high energies. It loses nothing: different states stay different. The states that come from such a move are dense, however large the amount is. -/
namespace Faithful
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve
open Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem slide_add (k m : Ahead) (q : Waves) : slide k (slide m q) = slide ⟨m.1 + k.1, by rw [Complex.add_re]; linarith [k.2, m.2]⟩ q := move_add k m q

theorem ahead_bar {r : ℝ} (h : 0 ≤ r) : (ahead r h).bar = ahead r h := Subtype.ext (Complex.conj_ofReal r)

theorem twice {r : ℝ} (h : 0 ≤ r) (q : Waves) : slide (ahead r h) (slide (ahead r h) q) = slide (ahead (2 * r) (by linarith)) q := by
  rw [slide_add]
  congr 2
  refine Subtype.ext ?_
  simp only [ahead]
  push_cast
  ring

/-- **A small move changes a state little.** -/
theorem near (q : Waves) {ε : ℝ} (e : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, ∀ h : 0 ≤ r, r < δ → ‖slide (ahead r h) q - q‖ < ε := by
  obtain ⟨m, mp, F, hF, hq⟩ := smooth (back q) q
  have a : ∀ r : ℝ, ∀ h : 0 ≤ r, ⟪q, slide (ahead r h) q⟫_ℂ = F (m + r) := fun r h => hq (ahead r h)
  have a0 : ⟪q, q⟫_ℂ = F m := by
    have := hq ⟨0, le_rfl⟩
    rw [move_zero, add_zero] at this
    exact this
  have mr : (m : ℂ) ∈ right := by simpa using right_real mp 0
  have c : ContinuousAt F m := ((hF m mr).differentiableAt (right_open.mem_nhds mr)).continuousAt
  obtain ⟨δ, dp, hd⟩ := Metric.continuousAt_iff.mp c (ε ^ 2 / 4) (by positivity)
  have b : ∀ r : ℝ, 0 ≤ r → r < δ → ‖F (m + r) - F m‖ < ε ^ 2 / 4 := fun r h hr => by
    rw [← dist_eq_norm]
    refine hd ?_
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg h]
    exact hr
  refine ⟨δ / 2, by positivity, fun r h hr => ?_⟩
  have b1 := b r h (by linarith)
  have b2 := b (2 * r) (by linarith) (by linarith)
  have s : ‖slide (ahead r h) q - q‖ ^ 2 = (F (m + (2 * r : ℝ)) - F m).re - 2 * (F (m + r) - F m).re := by
    have i1 : ‖slide (ahead r h) q‖ ^ 2 = (F (m + (2 * r : ℝ))).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), slide_inner, ahead_bar, twice, a]
      rfl
    have i2 : RCLike.re ⟪slide (ahead r h) q, q⟫_ℂ = (F (m + r)).re := by
      rw [slide_inner, ahead_bar, a]
      rfl
    have i3 : ‖q‖ ^ 2 = (F m).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), a0]
      rfl
    rw [norm_sub_sq (𝕜 := ℂ), i1, i2, i3, Complex.sub_re, Complex.sub_re]
    ring
  have r1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans b1.le)).1
  have r2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans b2.le)).2
  refine lt_of_pow_lt_pow_left₀ 2 e.le ?_
  rw [s]
  nlinarith [sq_nonneg ε, pow_pos e 2]

/-- The same move, on the whole Hilbert space. -/
theorem damps {r : ℝ} (h : 0 ≤ r) : ∃ f : Space →L[ℂ] Space, ∀ q, f (into q) = into (slide (ahead r h) q) := by
  let g : Waves →L[ℂ] Space := into.toContinuousLinearMap.comp ((slide (ahead r h)).mkContinuous 1 fun q => by rw [one_mul]; exact shorter h q)
  let e : Waves →L[ℂ] Space := into.toContinuousLinearMap
  exact ⟨g.extend e into_dense into.isometry.isUniformInducing, fun q => ContinuousLinearMap.extend_eq g e into_dense into.isometry.isUniformInducing q⟩

/-- Moving by the real amount `r` to the right, on the whole Hilbert space. -/
noncomputable def damp (r : ℝ) (h : 0 ≤ r) : Space →L[ℂ] Space := (damps h).choose

theorem damp_into (r : ℝ) (h : 0 ≤ r) (q : Waves) : damp r h (into q) = into (slide (ahead r h) q) := (damps h).choose_spec q

theorem damp_inner {r : ℝ} (h : 0 ≤ r) (x y : Space) : ⟪damp r h x, y⟫_ℂ = ⟪x, damp r h y⟫_ℂ := by
  refine into_dense.induction_on₂ (p := fun x y => ⟪damp r h x, y⟫_ℂ = ⟪x, damp r h y⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop)) (fun q s => ?_) x y
  show ⟪damp r h (into q), into s⟫_ℂ = ⟪into q, damp r h (into s)⟫_ℂ
  rw [damp_into, damp_into, into.inner_map_map, into.inner_map_map, slide_inner, ahead_bar]

theorem damp_twice {r : ℝ} (h : 0 ≤ r) (x : Space) : damp r h (damp r h x) = damp (2 * r) (by linarith) x :=
  same ((damp r h).continuous.comp (damp r h).continuous) (damp _ _).continuous (fun q => by
    show damp r h (damp r h (into q)) = _
    rw [damp_into, damp_into, damp_into, twice]) x

/-- **Damping loses nothing.** -/
theorem damp_injective {r : ℝ} (h : 0 ≤ r) {x : Space} (z : damp r h x = 0) : x = 0 := by
  have all : ∀ n : ℕ, ∃ s : ℝ, ∃ hs : 0 ≤ s, s * 2 ^ n = r ∧ damp s hs x = 0 := fun n => by
    induction n with
    | zero => exact ⟨r, h, by simp, z⟩
    | succ n ih =>
      obtain ⟨s, hs, e, hz⟩ := ih
      refine ⟨s / 2, by linarith, by rw [← e, pow_succ]; ring, ?_⟩
      have t := damp_twice (r := s / 2) (by linarith) x
      have : damp (2 * (s / 2)) (by linarith) x = 0 := by
        convert hz using 2
        ring_nf
      rw [this] at t
      have n0 : ⟪damp (s / 2) (by linarith) x, damp (s / 2) (by linarith) x⟫_ℂ = 0 := by rw [damp_inner, t, inner_zero_right]
      exact inner_self_eq_zero.mp n0
  have o : ∀ q : Waves, ⟪x, into q⟫_ℂ = 0 := fun q => by
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨δ, dp, hd⟩ := near q (ε := ε / (‖x‖ + 1)) (by positivity)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / δ) (one_lt_two (α := ℝ))
    obtain ⟨s, hs, es, hz⟩ := all n
    have small : s < δ := by
      rw [div_lt_iff₀ dp, ← es] at hn
      have p : (0 : ℝ) < 2 ^ n := by positivity
      nlinarith
    have zero : ⟪x, into (slide (ahead s hs) q)⟫_ℂ = 0 := by rw [← damp_into, ← damp_inner, hz, inner_zero_left]
    have eq : ⟪x, into q⟫_ℂ = ⟪x, into q - into (slide (ahead s hs) q)⟫_ℂ := by rw [inner_sub_right, zero, sub_zero]
    rw [eq]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [← map_sub, into.norm_map, norm_sub_rev]
    have b := (hd s hs small).le
    calc ‖x‖ * ‖slide (ahead s hs) q - q‖ ≤ (‖x‖ + 1) * (ε / (‖x‖ + 1)) := by
          refine mul_le_mul (by linarith) b (norm_nonneg _) (by positivity)
      _ = ε := by field_simp
  have f : (fun v => ⟪x, v⟫_ℂ) = fun _ => 0 := into_dense.equalizer (by fun_prop) (by fun_prop) (funext o)
  exact inner_self_eq_zero.mp (congrFun f x)

/-- An amount is a real amount and a time. -/
theorem split (k : Ahead) (q : Waves) : slide k q = pass k.1.im (slide (ahead k.1.re k.2) q) := by
  show slide k q = slide (later k.1.im) (slide (ahead k.1.re k.2) q)
  rw [slide_add]
  congr 2
  exact Subtype.ext (Complex.re_add_im k.1).symm

/-- **Different states stay different**, whatever the amount. -/
theorem slide_injective (k : Ahead) : Function.Injective (slide k) := by
  refine (injective_iff_map_eq_zero _).mpr fun q h => ?_
  rw [split] at h
  have h' : slide (ahead k.1.re k.2) q = 0 := (pass k.1.im).injective (by rw [h, map_zero])
  have := damp_injective k.2 (x := into q) (by rw [damp_into, h', map_zero])
  exact into.injective (by rw [this, map_zero])

/-- The states that come from a move by more than `R`. -/
def Deep (R : ℝ) : Submodule ℂ Waves where
  carrier := {u | ∃ k : Ahead, R < k.1.re ∧ ∃ q, slide k q = u}
  zero_mem' := ⟨⟨(|R| + 1 : ℝ), by rw [Complex.ofReal_re]; positivity⟩, by rw [Complex.ofReal_re]; linarith [le_abs_self R], 0, map_zero _⟩
  smul_mem' := by
    rintro a _ ⟨k, hk, q, rfl⟩
    exact ⟨k, hk, a • q, map_smul _ _ _⟩
  add_mem' := by
    rintro _ _ ⟨k, hk, q, rfl⟩ ⟨m, hm, r, rfl⟩
    have go : ∀ (k m : Ahead) (q r : Waves), k.1.re ≤ m.1.re → ∃ p, slide k p = slide k q + slide m r := fun k m q r le => by
      have e : slide m r = slide k (slide ⟨m.1 - k.1, by rw [Complex.sub_re]; linarith⟩ r) := by
        rw [slide_add]
        congr 2
        exact Subtype.ext (sub_add_cancel _ _).symm
      exact ⟨q + slide ⟨m.1 - k.1, by rw [Complex.sub_re]; linarith⟩ r, by rw [map_add, ← e]⟩
    rcases le_total k.1.re m.1.re with le | le
    · obtain ⟨p, hp⟩ := go k m q r le
      exact ⟨k, hk, p, hp⟩
    · obtain ⟨p, hp⟩ := go m k r q le
      exact ⟨m, hm, p, by rw [hp, add_comm]⟩

/-- **These states are dense**, for every amount. -/
theorem deep_dense (R : ℝ) : Dense (into '' (Deep R : Set Waves)) := by
  have h : (((Deep R).map into.toLinearMap).topologicalClosure) = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    have pos : (0 : ℝ) ≤ |R| + 1 := by positivity
    refine damp_injective pos ?_
    have o : ∀ q, ⟪damp (|R| + 1) pos x, into q⟫_ℂ = 0 := fun q => by
      have z : ⟪into (slide (ahead (|R| + 1) pos) q), x⟫_ℂ = 0 := (Submodule.mem_orthogonal _ x).mp hx _ ⟨slide (ahead (|R| + 1) pos) q, ⟨ahead (|R| + 1) pos, by simp only [ahead, Complex.ofReal_re]; linarith [le_abs_self R], q, rfl⟩, rfl⟩
      rw [damp_inner, damp_into, ← inner_conj_symm, z, map_zero]
    have f : (fun v => ⟪damp (|R| + 1) pos x, v⟫_ℂ) = fun _ => 0 := into_dense.equalizer (by fun_prop) (by fun_prop) (funext o)
    exact inner_self_eq_zero.mp (congrFun f _)
  have := (Submodule.dense_iff_topologicalClosure_eq_top).mpr h
  exact this

#print axioms slide_add
#print axioms ahead_bar
#print axioms twice
#print axioms near
#print axioms damps
#print axioms damp_into
#print axioms damp_inner
#print axioms damp_twice
#print axioms damp_injective
#print axioms split
#print axioms slide_injective
#print axioms deep_dense
end Faithful
