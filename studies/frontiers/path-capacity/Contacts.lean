import Frontiers.path_capacity.Bound
import Frontiers.path_capacity.Flux

/-! Contact geometry on a compact subset of a real interval.
We do not assume that contacts are atoms or that the set is countable.
The analytic first-variation inputs are listed in Laws below. -/
namespace PathContact
open Set Filter Topology
noncomputable section

theorem right_sign {q : ℝ → ℝ} {t L r : ℝ}
    (h : HasDerivWithinAt q r (Ioi t) t)
    (hz : q t = 0) (lt : t < L) (maximal : ∀ u ∈ Icc t L, q u ≤ 0) : r ≤ 0 := by
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).mp h)
  filter_upwards [Ioo_mem_nhdsGT lt] with u hu
  rw [slope_def_field, hz, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (maximal u (Ioo_subset_Icc_self hu))
    (sub_nonneg.mpr hu.1.le)

theorem left_sign {q : ℝ → ℝ} {t r : ℝ}
    (h : HasDerivWithinAt q r (Iio t) t)
    (hz : q t = 0) (lt : 0 < t) (maximal : ∀ u ∈ Icc 0 t, q u ≤ 0) : 0 ≤ r := by
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' notMem_Iio_self).mp h)
  filter_upwards [Ioo_mem_nhdsLT lt] with u hu
  rw [slope_def_field, hz, sub_zero]
  exact div_nonneg_of_nonpos (maximal u (Ioo_subset_Icc_self hu))
    (sub_nonpos.mpr hu.2.le)

/-- A strictly negative outgoing derivative opens a real interval with
no further contact. Compactness then supplies a least later point. -/
theorem successor {S : Set ℝ} {q : ℝ → ℝ} {t r L : ℝ} (compact : IsCompact S)
    (last : L ∈ S) (lt : t < L) (zero : ∀ u ∈ S, q u = 0) (ht : t ∈ S)
    (h : HasDerivWithinAt q r (Ioi t) t) (neg : r < 0) :
    ∃ u ∈ S, t < u ∧ ∀ v ∈ S, t < v → u ≤ v := by
  have small := ((hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).mp h).eventually
    (gt_mem_nhds neg)
  obtain ⟨z,tz,gap⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp small
  have after (v : ℝ) (hv : v ∈ S) (tv : t < v) : z ≤ v := by
    by_contra! bad
    have e : slope q t v < 0 := gap ⟨tv,bad⟩
    simp [slope_def_field, zero v hv, zero t ht] at e
  obtain ⟨u,mem,least⟩ := (compact.inter_right (isClosed_Ici (a := z))).exists_isLeast
    ⟨L,last,after L last lt⟩
  exact ⟨u,mem.1,lt_of_lt_of_le tz mem.2,fun v hv tv => least ⟨hv,after v hv tv⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Values at contacts. h is Hx, u and v are incoming and outgoing
velocities. p is the point mass, which can a priori be zero. -/
structure Data (E : Type*) where
  S : Set ℝ
  L : ℝ
  b : ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  x : ℝ → E
  h : ℝ → E
  u : ℝ → E
  v : ℝ → E

def Next (d : Data E) (t z : ℝ) : Prop :=
  t ∈ d.S ∧ z ∈ d.S ∧ t < z ∧ ∀ r ∈ d.S, t < r → z ≤ r

/-- On a free arc write c,s for the cosine and sine of the distance,
and k for H applied to the outgoing velocity. No lower gap size or
sign of the sine is imposed. -/
def Arc (d : Data E) (t z : ℝ) : Prop :=
  ∃ (c s : ℝ) (k : E), c^2+s^2=1 ∧
    d.x z = c • d.x t + s • d.v t ∧
    d.u z = (-s) • d.x t + c • d.v t ∧
    d.h z = c • d.h t + s • k ∧
    inner ℝ (d.x t) k = inner ℝ (d.v t) (d.h t)

structure Laws (d : Data E) : Prop where
  length : 0 < d.L
  pressure : 0 < d.b
  compact : IsCompact d.S
  first : 0 ∈ d.S
  last : d.L ∈ d.S
  range : d.S ⊆ Icc 0 d.L
  mass : ∀ t ∈ d.S, 0 ≤ d.p t
  maximal : ∀ t ∈ Icc 0 d.L, d.q t ≤ 0
  zero : ∀ t ∈ d.S, d.q t = 0
  form : ∀ t ∈ d.S, inner ℝ (d.x t) (d.h t) = 0
  left : ∀ t ∈ d.S, 0 < t →
    HasDerivWithinAt d.q (2*inner ℝ (d.u t) (d.h t)) (Iio t) t
  right : ∀ t ∈ d.S, t < d.L →
    HasDerivWithinAt d.q (2*inner ℝ (d.v t) (d.h t)) (Ioi t) t
  start : d.u 0 = 0
  stop : d.v d.L = 0
  in_unit : ∀ t ∈ d.S, 0 < t → ‖d.u t‖ = 1
  out_unit : ∀ t ∈ d.S, t < d.L → ‖d.v t‖ = 1
  jump : ∀ t ∈ d.S, d.p t • d.h t = d.b • (d.u t - d.v t)
  free : ∀ t z, Next d t z → Arc d t z

variable {d : Data E}

theorem nonpos (h : Laws d) {t : ℝ} (ht : t ∈ d.S) (lt : t < d.L) :
    inner ℝ (d.v t) (d.h t) ≤ 0 := by
  have m := right_sign (h.right t ht lt) (h.zero t ht) lt
    (fun r hr => h.maximal r ⟨(h.range ht).1.trans hr.1,hr.2⟩)
  linarith

theorem nonneg (h : Laws d) {t : ℝ} (ht : t ∈ d.S) (lt : 0 < t) :
    0 ≤ inner ℝ (d.u t) (d.h t) := by
  have m := left_sign (h.left t ht lt) (h.zero t ht) lt
    (fun r hr => h.maximal r ⟨hr.1,hr.2.trans (h.range ht).2⟩)
  linarith

theorem arc_data (h : Laws d) {t z : ℝ} (next : Next d t z) :
    ∃ c s r : ℝ, c^2+s^2 = 1 ∧
      2*c*s*inner ℝ (d.v t) (d.h t) + s^2*r = 0 ∧
      inner ℝ (d.u z) (d.h z) = (c^2-s^2)*inner ℝ (d.v t) (d.h t) + c*s*r := by
  obtain ⟨c,s,k,unit,a,b,e,sym⟩ := h.free t z next
  have f := h.form z next.2.1
  rw [a,e] at f
  refine ⟨c,s,inner ℝ (d.v t) k,unit,?_,?_⟩
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      sym, h.form t next.1] at f
    linear_combination f
  · rw [b,e]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      sym, h.form t next.1]
    ring

theorem reflect (h : Laws d) {t z : ℝ} (next : Next d t z)
    (out : inner ℝ (d.v t) (d.h t) < 0) :
    inner ℝ (d.u z) (d.h z) = -inner ℝ (d.v t) (d.h t) := by
  obtain ⟨c,s,r,circ,e,f⟩ := arc_data h next
  rcases lt_trichotomy 0 s with pos|zero|neg
  · exact f.trans (PathFlux.next_zero _ _ _ _ pos circ e)
  · have nn := nonneg h next.2.1 (lt_of_le_of_lt (h.range next.1).1 next.2.2.1)
    subst s
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at circ
    simp [circ] at f
    linarith
  · have q := PathFlux.next_zero (inner ℝ (d.v t) (d.h t)) r (-s) (-c)
      (neg_pos.mpr neg) (by simpa only [neg_sq] using circ) (by linear_combination e)
    rw [f]
    linear_combination q

end
end PathContact
