import Cluster
import Plans
import Carry
import Deficit

/- **No observable belongs to a stretch of time.** Take any plan that averages products of all entries of the metric, at any number of instants, and leaves out some stretch of time, however short. If it and its adjoint can be applied to empty space, so that the results are states, then the results are multiples of empty space. -/
namespace Silent
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Deficit Cluster Trains Plans Strip
open Carry (plain)
open Filter Topology Metric Set
open scoped ComplexConjugate InnerProductSpace

/-- A smooth function, conjugated before and after, is smooth. -/
theorem conj_smooth {f : ℂ → ℂ} {y : ℂ} (h : DifferentiableAt ℂ f (conj y)) : DifferentiableAt ℂ (fun y => conj (f (conj y))) y := by
  obtain ⟨f', hf⟩ : ∃ f', HasDerivAt f f' (conj y) := ⟨_, h.hasDerivAt⟩
  refine HasDerivAt.differentiableAt (f' := conj f') ?_
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  refine (hf.comp (Complex.continuous_conj.tendsto y)).congr fun u => ?_
  simp only [Function.comp_apply]
  rw [← map_sub, RCLike.norm_conj, ← RCLike.norm_conj (f (conj u) - f (conj y) - (conj (u - y)) • f')]
  simp

/-- The word of a script at the point `y`, if this is far enough to the right. -/
noncomputable def lay (y : ℂ) (w : Script) : Word Place := w.map fun p => ((if h : 1 / 2 < (p.1.1 + y).re then ⟨p.1.1 + y, h⟩ else ⟨1, by norm_num⟩, p.1.2), p.2)

variable {δ κ : ℝ} {w : Script}

theorem lay_plain {y : ℂ} (h : ∀ l ∈ w, 1 / 2 < (l.1.1 + y).re) : plain (lay y w) = shiftBy y w := by
  rw [plain, lay, shiftBy, List.map_map]
  refine List.map_congr_left fun l hl => ?_
  simp only [Function.comp_apply, dif_pos (h l hl)]

theorem right_of (d8 : 1 / 2 + δ ≤ κ) (hw : ∀ l ∈ w, ‖l.1.1‖ < δ) {y : ℂ} (hy : κ ≤ y.re) : ∀ l ∈ w, 1 / 2 < (l.1.1 + y).re := fun l hl => by
  have := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (hw l hl))).1
  rw [Complex.add_re]
  linarith

theorem lay_move (d8 : 1 / 2 + δ ≤ κ) (hw : ∀ l ∈ w, ‖l.1.1‖ < δ) {y : ℂ} (hy : κ < y.re) : go (y - κ) (state (word (lay κ w))) = state (word (lay y w)) := by
  have k0 : 0 ≤ (y - κ).re := by rw [Complex.sub_re, Complex.ofReal_re]; linarith
  rw [go_eq k0, move_state, shift_word]
  refine congrArg (fun v => state (word v)) ?_
  rw [Shift.carried, lay, lay, List.map_map]
  refine List.map_congr_left fun l hl => ?_
  refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
  have h1 := right_of d8 hw (y := κ) (by rw [Complex.ofReal_re]) l hl
  simp only [Function.comp_apply, dif_pos h1, dif_pos (right_of d8 hw hy.le l hl), shifted]
  ring

/-- **The overlap of a vector with the waves of a script**, as a function of the point. -/
noncomputable def seen (κ : ℝ) (Ψ : Space) (w : Script) (y : ℂ) : ℂ := ⟪Ψ, into (go (y - κ) (state (word (lay κ w))) : Waves)⟫_ℂ

theorem moved_right {y : ℂ} (hy : κ < y.re) : y - κ ∈ right := by
  show 0 < (y - κ).re
  rw [Complex.sub_re, Complex.ofReal_re]
  linarith

theorem seen_smooth (Ψ : Space) (w : Script) : DifferentiableOn ℂ (seen κ Ψ w) {y | κ < y.re} :=
  (flow_smooth Ψ (state (word (lay κ w)))).comp (differentiableOn_id.sub_const _) fun _ hy => moved_right hy

theorem seen_small (Ψ : Space) (w : Script) {y : ℂ} (hy : κ < y.re) : ‖seen κ Ψ w y‖ ≤ ‖Ψ‖ * ‖into (state (word (lay κ w)))‖ := by
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [go_eq (le_of_lt (moved_right hy)), into.norm_map, into.norm_map]
  exact slide_short _ _

/-- At infinity only empty space is left. -/
theorem seen_far (Ψ : Space) (w : Script) : Tendsto (fun n : ℕ => seen κ Ψ w ((n : ℝ) + κ : ℝ)) atTop (𝓝 (⟪Ψ, into empty⟫_ℂ * ⟪empty, (state (word (lay κ w)) : Waves)⟫_ℂ)) := by
  have f := damp_far (s := fun n : ℕ => (n : ℝ)) (fun n => Nat.cast_nonneg n) tendsto_natCast_atTop_atTop (state (word (lay κ w)) : Waves) Ψ
  have g := (Complex.continuous_conj.tendsto _).comp f
  rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm] at g
  refine g.congr fun n => ?_
  show conj ⟪into _, damp _ _ Ψ⟫_ℂ = _
  rw [inner_conj_symm, damp_inner, damp_into, seen]
  congr 2
  have k0 : (0 : ℝ) ≤ (((n : ℝ) + κ : ℝ) - κ : ℂ).re := by simp
  rw [go_eq k0]
  refine congrArg (fun k => move k _) (Subtype.ext ?_)
  show ((n : ℝ) : ℂ) = _
  push_cast
  ring

/-- The overlap with empty space does not depend on the point. -/
theorem empty_lay (d8 : 1 / 2 + δ ≤ κ) (hw : ∀ l ∈ w, ‖l.1.1‖ < δ) {y : ℂ} (hy : κ < y.re) : ⟪empty, (state (word (lay y w)) : Waves)⟫_ℂ = ⟪empty, (state (word (lay κ w)) : Waves)⟫_ℂ := by
  have k0 : 0 ≤ (y - κ).re := le_of_lt (moved_right hy)
  rw [← lay_move d8 hw hy, go_eq k0]
  have := slide_inner (Ahead.bar ⟨y - κ, k0⟩) empty (state (word (lay κ w)))
  have b : (Ahead.bar ⟨y - κ, k0⟩).bar = ⟨y - κ, k0⟩ := Subtype.ext (Complex.conj_conj _)
  rw [b] at this
  rw [show slide _ _ = move _ _ from rfl] at this
  exact this.symm.trans (congrArg (fun v => ⟪v, _⟫_ℂ) (move_vac _))

/-- **No observable belongs to a stretch of time, not even behind a thin haze.** Let a plan `A` leave out the instants between `p` and `q`. The whole plan is seen through a haze in time of the width `ε`, less than one half, which moves the points of the waves by `ε`. Let `Ψ` be a state whose overlaps with waves are what `A` gives behind the haze, and `Φ` one for the adjoint of `A`. It is enough to know this for waves that lie far to the right. Then `Ψ` is a multiple of empty space, and so is `Φ`. -/
theorem silent_haze {p q ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε < 1 / 2) (pq : p < q) (A : Plan p q) (R : ℝ) (Ψ Φ : Space) (h : ∀ w : Word Place, (∀ l ∈ w, R < l.1.1.1.re) → ⟪Ψ, into (state (word w) : Waves)⟫_ℂ = value A (shiftBy ε (plain w)))
    (h' : ∀ w : Word Place, (∀ l ∈ w, R < l.1.1.1.re) → ⟪Φ, into (state (word w) : Waves)⟫_ℂ = value (adj A) (shiftBy ε (plain w))) : Ψ = conj (value A []) • into empty := by
  -- how close together the waves have to be
  let η := (1 / 2 - ε) / 4
  have η0 : 0 < η := by simp only [η]; linarith
  have η1 : η ≤ 1 / 8 := by simp only [η]; linarith
  have ηε : 1 - 3 * η = ε + (1 / 2 + η) := by simp only [η]; ring
  let κ := 1 / 2 + η
  let δ := min η ((q - p) / 4)
  have d8 : δ ≤ η := min_le_left _ _
  have dκ : 1 / 2 + δ ≤ κ := by simp only [κ]; linarith
  have dq : δ ≤ (q - p) / 4 := min_le_right _ _
  have d0 : 0 < δ := lt_min η0 (by linarith)
  have pq' : p + δ < q - δ := by linarith
  have add : ∀ (y z : ℂ) (w : Script), shiftBy y (shiftBy z w) = shiftBy (z + y) w := fun y z w => by
    rw [shiftBy, shiftBy, shiftBy, List.map_map]
    exact List.map_congr_left fun l _ => Prod.ext (Prod.ext (add_assoc _ _ _) rfl) rfl
  -- the value far to the right
  have read : ∀ (B : Plan p q) (Ψ : Space), (∀ w : Word Place, (∀ l ∈ w, R < l.1.1.1.re) → ⟪Ψ, into (state (word w) : Waves)⟫_ℂ = value B (shiftBy ε (plain w))) →
      ∀ w : Script, (∀ l ∈ w, ‖l.1.1‖ < δ) → ∀ y : ℂ, |R| + 2 < y.re → seen κ Ψ w (y - ε) = value B (shiftBy y w) := fun B Ψ h w hw y hy => by
    have ye : (y - ε).re = y.re - ε := by rw [Complex.sub_re, Complex.ofReal_re]
    have y1 : κ < (y - ε).re := by rw [ye]; simp only [κ]; linarith [abs_nonneg R]
    have r := right_of dκ hw y1.le
    rw [seen, lay_move dκ hw y1, h _ fun l hl => ?_, lay_plain r, add, sub_add_cancel]
    obtain ⟨l', h1, rfl⟩ := List.mem_map.mp hl
    simp only [dif_pos (r l' h1)]
    have := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (hw l' h1))).1
    rw [Complex.add_re, ye]
    linarith [le_abs_self R]
  -- the point does not matter
  have still : ∀ w : Script, (∀ l ∈ w, ‖l.1.1‖ < δ) → ∀ y z : ℂ, κ < y.re → κ < z.re → seen κ Ψ w y = seen κ Ψ w z := fun w hw y z hy hz => by
    have hv : ∀ l ∈ over w, ‖l.1.1‖ < δ := fun l hl => by
      obtain ⟨l', h1, rfl⟩ := List.mem_map.mp hl
      simpa using hw l' h1
    have len : ∀ u, (shiftBy u w).length = w.length := fun u => List.length_map _
    have re : ∀ {y : ℂ}, (y - ε).re = y.re - ε := fun {y} => by rw [Complex.sub_re, Complex.ofReal_re]
    have into' : ∀ {y : ℂ}, 1 - 3 * η < y.re → κ < (y - ε).re := fun {y} hy => by rw [re]; simp only [κ]; linarith
    have further : ∀ {y : ℂ}, 1 - 2 * η ≤ y.re → κ < (y - ε).re := fun {y} hy => into' (by linarith)
    let D := ∑' n, (∑ B, ∫ t, ‖A.G n t B‖ ∂A.μ n) * ((swell η ^ w.length) ^ n * A.limit n)
    let C1 := ‖Ψ‖ * ‖into (state (word (lay κ w)))‖
    let C2 := ‖signs w‖ * (‖Φ‖ * ‖into (state (word (lay κ (over w))))‖)
    have both := Strip.around (P := fun y => value A (shiftBy y w)) (F := fun y => seen κ Ψ w (y - ε)) (F' := fun y => signs w * conj (seen κ Φ (over w) (conj y - ε))) (C := max D (max C1 C2)) (L := |R| + 2) η0 η1 pq'
      (fun y hy => value_smooth d8 (fun l hl => (hw l hl).le) hy) (fun y hy => ?_) ((seen_smooth Ψ w).comp (differentiableOn_id.sub_const _) fun _ hy => into' hy) (fun y hy => ?_) (read A Ψ h w hw) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
      (y := y + ε) (z := z + ε) (by rw [Complex.add_re, Complex.ofReal_re, ηε]; simp only [κ] at hy; linarith) (by rw [Complex.add_re, Complex.ofReal_re, ηε]; simp only [κ] at hz; linarith)
    · simpa only [add_sub_cancel_right] using both
    · have safe : Safe p q η (shiftBy y w) := fun l hl t _ => by
        obtain ⟨l', h1, rfl⟩ := List.mem_map.mp hl
        have a := abs_le.mp ((Complex.abs_re_le_norm _).trans (hw l' h1).le)
        have b := abs_le.mp hy
        constructor
        · refine le_trans ?_ (Complex.abs_re_le_norm _)
          have : (l'.1.1 + y + t * Complex.I - 1).re = l'.1.1.re + y.re - 1 := by simp
          show η ≤ |(l'.1.1 + y + t * Complex.I - 1).re|
          rw [this, abs_of_neg (by linarith [a.2, b.2])]
          linarith [a.2, b.2]
        · refine le_trans ?_ (Complex.abs_re_le_norm _)
          have : (l'.1.1 + y + t * Complex.I + 1).re = l'.1.1.re + y.re + 1 := by simp
          show η ≤ |(l'.1.1 + y + t * Complex.I + 1).re|
          rw [this, abs_of_pos (by linarith [a.1, b.1])]
          linarith [a.1, b.1]
      have := value_small (A := A) η0 safe
      rw [len] at this
      exact this.trans (le_max_left _ _)
    · exact (seen_small Ψ w (further hy)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have o : IsOpen {y : ℂ | κ < y.re} := isOpen_lt continuous_const Complex.continuous_re
      have hy' : κ < (conj y - ε).re := into' (by rw [Complex.conj_re]; exact hy)
      have c : DifferentiableAt ℂ (fun y => seen κ Φ (over w) (y - ε)) (conj y) := DifferentiableAt.comp (g := seen κ Φ (over w)) (conj y) ((seen_smooth Φ (over w) (conj y - ε) hy').differentiableAt (o.mem_nhds hy')) (differentiableAt_id.sub_const _)
      have := conj_smooth c
      exact (this.const_mul (signs w)).differentiableWithinAt
    · rw [norm_mul, RCLike.norm_conj]
      refine (mul_le_mul_of_nonneg_left (seen_small Φ (over w) (further (by rw [Complex.conj_re]; exact hy))) (norm_nonneg _)).trans ((le_max_right _ _).trans (le_max_right _ _))
    · show signs w * conj (seen κ Φ (over w) (conj y - ε)) = value A (shiftBy (-y) w)
      rw [value_over, over_shift, signs_shift, map_neg, neg_neg, read (adj A) Φ h' (over w) hv _ (by rw [Complex.conj_re]; exact hy)]
  -- so nothing but empty space is left
  have none : ∀ w : Script, (∀ l ∈ w, ‖l.1.1‖ < δ) → ∀ y : ℂ, κ < y.re → seen κ Ψ w y = ⟪Ψ, into empty⟫_ℂ * ⟪empty, (state (word (lay κ w)) : Waves)⟫_ℂ := fun w hw y hy => by
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := seen κ Ψ w y)).congr' ?_) (seen_far Ψ w)
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine still w hw _ _ hy ?_
    rw [Complex.ofReal_re]
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  have start : ⟪Ψ, into empty⟫_ℂ = value A [] := h [] (by simp)
  refine sub_eq_zero.mp (cluster d0 1 fun y w hy near => ?_)
  let u : Script := w.map fun l => ((l.1.1.1 - y, l.1.2), l.2)
  have hu : ∀ l ∈ u, ‖l.1.1‖ < δ := fun l hl => by
    obtain ⟨l', h1, rfl⟩ := List.mem_map.mp hl
    exact near l' h1
  have y1 : κ < (y : ℂ).re := by rw [Complex.ofReal_re]; simp only [κ]; linarith
  have same : lay y u = w := by
    rw [lay, List.map_map]
    refine (List.map_congr_left fun l hl => ?_).trans (List.map_id _)
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
    have e : l.1.1.1 - y + y = l.1.1.1 := sub_add_cancel _ _
    have : 1 / 2 < (l.1.1.1 - y + (y : ℂ)).re := by rw [e]; exact l.1.1.2
    simp only [Function.comp_apply, dif_pos this, id]
    exact e
  have a := none u hu y y1
  rw [seen, lay_move dκ hu y1, ← empty_lay dκ hu y1, same] at a
  rw [inner_sub_left, inner_smul_left, Complex.conj_conj, a, start, into.inner_map_map, sub_self]

/-- **No observable belongs to a stretch of time**: the same without a haze. -/
theorem silent {p q : ℝ} (pq : p < q) (A : Plan p q) (R : ℝ) (Ψ Φ : Space) (h : ∀ w : Word Place, (∀ l ∈ w, R < l.1.1.1.re) → ⟪Ψ, into (state (word w) : Waves)⟫_ℂ = value A (plain w))
    (h' : ∀ w : Word Place, (∀ l ∈ w, R < l.1.1.1.re) → ⟪Φ, into (state (word w) : Waves)⟫_ℂ = value (adj A) (plain w)) : Ψ = conj (value A []) • into empty := by
  have z : ∀ w : Script, shiftBy ((0 : ℝ) : ℂ) w = w := fun w => by
    rw [shiftBy]
    refine (List.map_congr_left fun l _ => ?_).trans (List.map_id _)
    simp
  exact silent_haze le_rfl (by norm_num) pq A R Ψ Φ (fun w hw => by rw [z]; exact h w hw) fun w hw => by rw [z]; exact h' w hw

#print axioms conj_smooth
#print axioms lay_plain
#print axioms right_of
#print axioms lay_move
#print axioms moved_right
#print axioms seen_smooth
#print axioms seen_small
#print axioms seen_far
#print axioms empty_lay
#print axioms silent_haze
#print axioms silent
end Silent
