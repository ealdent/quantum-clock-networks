import Entry
import Runs

/- The trial solution for a universe that new waves enter all the time: each
   wave is a quantum field in the given expansion, and the matter turns with
   one time. What it misses adds up wave by wave. -/
namespace Ahead
open Filter Topology Complex Quiet Crowd Entry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The waves and the energy H of the matter, which does not touch them. -/
structure Stage (h p : ℕ → Module.End ℂ F) (H : F →L[ℂ] F) (N : ℕ) : Prop where
  waves : Waves h p N
  sym : ∀ x y, inner ℂ (H x) y = inner ℂ x (H y)
  free : ∀ j < N, Commute (H : F →ₗ[ℂ] F) (h j) ∧ Commute (H : F →ₗ[ℂ] F) (p j)

/-- The energy of the first n waves without their means, and of the matter, as a
    fraction of the background. -/
noncomputable def full (w : Sky) (h p : ℕ → Module.End ℂ F) (H : F →L[ℂ] F) (n : ℕ) (s : ℝ) : Module.End ℂ F :=
  all h p (w.b₁ s) (w.β s) (fun j => w.z j s) n + ((w.b₃ s : ℝ) : ℂ) • (H : F →ₗ[ℂ] F)

/-- How this energy changes when only the universe grows. -/
noncomputable def drift (w : Sky) (h p : ℕ → Module.End ℂ F) (H : F →L[ℂ] F) (n : ℕ) (s : ℝ) : Module.End ℂ F :=
  -(∑ j ∈ Finset.range n, act (h j) (p j) ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s)) + ((-2 * w.q * w.b₃ s / s : ℝ) : ℂ) • (H : F →ₗ[ℂ] F)

/-- **The waves as quantum fields and the matter with its own time.** Between
    the entries of wave n and wave n+1 the state g obeys Schrödinger's equation with the energies of the
    first n+1 waves and of the matter. A wave that has not entered stays as it is. -/
structure Rest (w : Sky) (h p : ℕ → Module.End ℂ F) (H : F →L[ℂ] F) (N : ℕ) (g : ℝ → F) : Prop where
  bell : ∀ j < N, ∀ s, w.S 0 ≤ s → Bell (h j) (p j) (w.z j s) (g s)
  cont : ContinuousOn g (Set.Ici (w.S 0))
  conth : ∀ j < N, ContinuousOn (fun s => (h j ^ 2) (g s)) (Set.Ici (w.S 0))
  contp : ∀ j < N, ContinuousOn (fun s => (p j ^ 2) (g s)) (Set.Ici (w.S 0))
  moves : ∀ n < N, ∀ s ∈ Set.Ioo (w.S n) (w.S (n + 1)), HasDerivAt g (-(I * ((w.pace s / 2 : ℝ) : ℂ)) • full w h p H (n + 1) s (g s)) s
  movesh : ∀ n < N, ∀ s ∈ Set.Ioo (w.S n) (w.S (n + 1)), ∀ j ≤ n, HasDerivAt (fun s => (h j ^ 2) (g s)) ((h j ^ 2) (-(I * ((w.pace s / 2 : ℝ) : ℂ)) • full w h p H (n + 1) s (g s))) s
  movesp : ∀ n < N, ∀ s ∈ Set.Ioo (w.S n) (w.S (n + 1)), ∀ j ≤ n, HasDerivAt (fun s => (p j ^ 2) (g s)) ((p j ^ 2) (-(I * ((w.pace s / 2 : ℝ) : ℂ)) • full w h p H (n + 1) s (g s))) s

variable {w : Sky} {h p : ℕ → Module.End ℂ F} {H : F →L[ℂ] F} {N : ℕ} {g : ℝ → F}

theorem act_at (a b : Module.End ℂ F) (α β : ℝ) (z : ℂ) (x : F) :
    act a b α β z x = ((α : ℝ) : ℂ) • (b ^ 2) x + ((β : ℝ) : ℂ) • (a ^ 2) x - ((share α β z : ℝ) : ℂ) • x := rfl

theorem full_at (n : ℕ) (s : ℝ) (x : F) : full w h p H n s x = (∑ j ∈ Finset.range n, act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) x) + ((w.b₃ s : ℝ) : ℂ) • H x := by
  rw [full, LinearMap.add_apply, all, LinearMap.sum_apply]; rfl

theorem drift_at (n : ℕ) (s : ℝ) (x : F) :
    drift w h p H n s x = -(∑ j ∈ Finset.range n, act (h j) (p j) ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) x) + ((-2 * w.q * w.b₃ s / s : ℝ) : ℂ) • H x := by
  rw [drift, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply]; rfl

theorem inside {n : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (w.S n) (w.S (n + 1))) {j : ℕ} (hj : j ≤ n) : w.S j < s := (w.mono hj).trans_lt hs.1

/-- The energies are symmetric. -/
theorem full_sym (st : Stage h p H N) {n : ℕ} (hn : n ≤ N) (s : ℝ) (x y : F) : inner ℂ (full w h p H n s x) y = inner ℂ x (full w h p H n s y) := by
  rw [full_at, full_at, inner_add_left, inner_add_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_ofReal, st.sym]
  congr 1
  exact Finset.sum_congr rfl fun j hj => act_sym (st.waves.one j ((Finset.mem_range.mp hj).trans_le hn)) _ _ _ _

/-- The coefficients change with the size. -/
theorem b₁_moves {s : ℝ} (s0 : 0 < s) : HasDerivAt w.b₁ (-((2 * w.q + 2) * w.b₁ s / s)) s := (Sky.fall s0).congr_deriv (by simp only [Sky.b₁]; ring)
theorem β_moves {s : ℝ} (s0 : 0 < s) (j : ℕ) : HasDerivAt (fun s => w.β s j) (-((2 * w.q - w.r) * w.β s j / s)) s :=
  ((show HasDerivAt w.b₂ _ s from Sky.fall s0).mul_const (w.κ j ^ 2)).congr_deriv (by simp only [Sky.β, Sky.b₂]; ring)
theorem b₃_moves {s : ℝ} (s0 : 0 < s) : HasDerivAt w.b₃ (-2 * w.q * w.b₃ s / s) s := (Sky.fall s0).congr_deriv (by simp only [Sky.b₃])

theorem lift {f : ℝ → ℝ} {f' s : ℝ} (d : HasDerivAt f f' s) : HasDerivAt (fun s => ((f s : ℝ) : ℂ)) ((f' : ℝ) : ℂ) s := d.ofReal_comp

/-- **How the energies change along the trial solution.** -/
theorem full_moves (tr : Rest w h p H N g) {n : ℕ} (hn : n < N) {s : ℝ} (hs : s ∈ Set.Ioo (w.S n) (w.S (n + 1))) :
    HasDerivAt (fun s => full w h p H (n + 1) s (g s))
      (drift w h p H (n + 1) s (g s) + full w h p H (n + 1) s (-(I * ((w.pace s / 2 : ℝ) : ℂ)) • full w h p H (n + 1) s (g s))) s := by
  have s0 : 0 < s := Sky.late (inside hs le_rfl).le
  set g' := -(I * ((w.pace s / 2 : ℝ) : ℂ)) • full w h p H (n + 1) s (g s) with hg'
  have e : (fun s => full w h p H (n + 1) s (g s)) = fun s => (∑ j ∈ Finset.range (n + 1), act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) (g s)) + ((w.b₃ s : ℝ) : ℂ) • H (g s) := funext fun s => full_at _ _ _
  rw [e, full_at, drift_at]
  have dH : HasDerivAt (fun s => ((w.b₃ s : ℝ) : ℂ) • H (g s)) (((w.b₃ s : ℝ) : ℂ) • H g' + ((-2 * w.q * w.b₃ s / s : ℝ) : ℂ) • H (g s)) s :=
    (lift (b₃_moves s0)).smul ((H.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (tr.moves n hn s hs))
  have dj : ∀ j ∈ Finset.range (n + 1), HasDerivAt (fun s => act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) (g s))
      (-act (h j) (p j) ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) (g s) + act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) g') s := fun j hj => by
    have jn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have a := (lift (b₁_moves (w := w) s0)).smul (tr.movesp n hn s hs j jn)
    have b := (lift (β_moves (w := w) s0 j)).smul (tr.movesh n hn s hs j jn)
    have c := (lift (Sky.part_moves (inside hs jn))).smul (tr.moves n hn s hs)
    refine ((a.add b).sub c).congr_deriv ?_
    rw [← hg', act_at, act_at, show share ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) = w.loss j s from rfl, show share (w.b₁ s) (w.β s j) (w.z j s) = w.part j s from rfl]
    push_cast
    module
  refine ((HasDerivAt.fun_sum dj).add dH).congr_deriv ?_
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

/-- The common phase. -/
noncomputable def phase (w : Sky) (s : ℝ) : ℝ := w.k * s ^ (w.q + 1) / (w.q + 1)
noncomputable def spin (w : Sky) (s : ℝ) : ℂ := exp (-(I * phase w s))

theorem spin_norm (s : ℝ) : ‖spin w s‖ = 1 := by
  rw [spin, show -(I * (phase w s : ℂ)) = ((-phase w s : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

theorem spin_moves {s : ℝ} (s0 : 0 < s) : HasDerivAt (spin w) (-(I * ((w.pace s : ℝ) : ℂ)) * spin w s) s := by
  have q0 := Sky.q0 (w := w)
  have d : HasDerivAt (phase w) (w.pace s) s := by
    refine (((Exact.power (w.q + 1) s0).const_mul w.k).div_const (w.q + 1)).congr_deriv ?_
    rw [Sky.pace, add_sub_cancel_right]; field_simp
  refine ((((lift d).const_mul I).neg).cexp).congr_deriv ?_
  simp only [spin, Pi.neg_apply]; ring

/-- The trial solution, its rate and what it misses. -/
noncomputable def wave (w : Sky) (g : ℝ → F) (s : ℝ) : F := spin w s • g s
noncomputable def rate (w : Sky) (h p : ℕ → Module.End ℂ F) (H : F →L[ℂ] F) (g : ℝ → F) (n : ℕ) (s : ℝ) : F :=
  (-I * spin w s) • (g s + (1 / 2 : ℂ) • full w h p H (n + 1) s (g s))
noncomputable def miss (w : Sky) (h p : ℕ → Module.End ℂ F) (H : F →L[ℂ] F) (g : ℝ → F) (n : ℕ) (s : ℝ) : F :=
  spin w s • ((1 / 4 : ℂ) • full w h p H (n + 1) s (full w h p H (n + 1) s (g s)) + (I / (2 * ((w.pace s : ℝ) : ℂ))) • drift w h p H (n + 1) s (g s))

theorem pace_pos {s : ℝ} (s0 : 0 < s) : 0 < w.pace s := mul_pos w.k0 (Real.rpow_pos_of_pos s0 _)

theorem wave_moves (tr : Rest w h p H N g) {n : ℕ} (hn : n < N) {s : ℝ} (hs : s ∈ Set.Ioo (w.S n) (w.S (n + 1))) :
    HasDerivAt (wave w g) (((w.pace s : ℝ) : ℂ) • rate w h p H g n s) s := by
  have s0 : 0 < s := Sky.late (inside hs le_rfl).le
  refine ((spin_moves s0).smul (tr.moves n hn s hs)).congr_deriv ?_
  rw [rate]
  push_cast
  module

/-- **The trial solution obeys the constraint up to what it misses.** -/
theorem rate_moves (tr : Rest w h p H N g) {n : ℕ} (hn : n < N) {s : ℝ} (hs : s ∈ Set.Ioo (w.S n) (w.S (n + 1))) :
    HasDerivAt (rate w h p H g n) (-(((w.pace s : ℝ) : ℂ) • (wave w g s + full w h p H (n + 1) s (wave w g s) + miss w h p H g n s))) s := by
  have s0 : 0 < s := Sky.late (inside hs le_rfl).le
  have P : ((w.pace s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pace_pos s0).ne'
  refine (((spin_moves s0).const_mul (-I)).smul ((tr.moves n hn s hs).add ((full_moves tr hn hs).const_smul (1 / 2 : ℂ)))).congr_deriv ?_
  rw [wave, miss, map_smul, map_smul]
  set K := full w h p H (n + 1) s with hK
  have i2 : I * I = -1 := I_mul_I
  have e : ((w.pace s : ℝ) : ℂ) * (I / (2 * ((w.pace s : ℝ) : ℂ))) = I / 2 := by field_simp
  have m : ((w.pace s : ℝ) : ℂ) • (spin w s • ((1 / 4 : ℂ) • K (K (g s)) + (I / (2 * ((w.pace s : ℝ) : ℂ))) • drift w h p H (n + 1) s (g s))) =
      (((w.pace s : ℝ) : ℂ) * spin w s / 4) • K (K (g s)) + (spin w s * (((w.pace s : ℝ) : ℂ) * (I / (2 * ((w.pace s : ℝ) : ℂ))))) • drift w h p H (n + 1) s (g s) := by module
  rw [smul_add ((w.pace s : ℝ) : ℂ), m, e]
  simp only [Pi.add_apply, Pi.smul_apply, ← hK]
  push_cast
  match_scalars <;> first
    | linear_combination ((w.pace s : ℝ) : ℂ) * spin w s * i2
    | linear_combination (((w.pace s : ℝ) : ℂ) * spin w s / 4) * i2
    | linear_combination (0 : ℂ) * i2

#print axioms full_sym
#print axioms full_moves
#print axioms wave_moves
#print axioms rate_moves
end Ahead
