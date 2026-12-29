import Layers
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/- Spacetimes to which the theorem of `Layers` applies. Take any space with distances whose bounded closed parts are compact, open or closed, flat or curved: our usual space without end, a sphere, any curved space without edges. Let time run beside it, over the whole line or over a stretch `I` of it, with the light speed one. If `I` is the whole line, this is a static universe, and for the usual space it is the flat spacetime of special relativity. A universe that expands evenly has the same light cones, if its time is measured by how far light gets. Then `I` may have a beginning and an end. A moment is a time at every place, such that light does not get from one place at this moment to another one. Two moments differ in a bounded part of space only. All moments of this kind will do, or a part of them that comes near to all, such as the smooth ones. -/
namespace Even
open Set Filter Topology Layers

/-- An event: a time in `I` and a place. -/
def Event (I : Set ℝ) (X : Type*) := {e : ℝ × X // e.1 ∈ I}

variable {I : Set ℝ} {o : ℝ} {X Y R : Type*} [MetricSpace X] [MetricSpace Y]

instance : TopologicalSpace (Event I X) := inferInstanceAs (TopologicalSpace {e : ℝ × X // e.1 ∈ I})
instance : T2Space (Event I X) := inferInstanceAs (T2Space {e : ℝ × X // e.1 ∈ I})

/-- The event `p` can influence `q` if light, or something slower, gets from `p` to `q`. -/
instance : PartialOrder (Event I X) where
  le p q := dist p.1.2 q.1.2 ≤ q.1.1 - p.1.1
  le_refl p := by show dist p.1.2 p.1.2 ≤ p.1.1 - p.1.1; rw [dist_self, sub_self]
  le_trans p q r h k := by
    have h : dist p.1.2 q.1.2 ≤ q.1.1 - p.1.1 := h
    have k : dist q.1.2 r.1.2 ≤ r.1.1 - q.1.1 := k
    show dist p.1.2 r.1.2 ≤ r.1.1 - p.1.1
    linarith [dist_triangle p.1.2 q.1.2 r.1.2]
  le_antisymm p q h k := by
    have h : dist p.1.2 q.1.2 ≤ q.1.1 - p.1.1 := h
    have k : dist q.1.2 p.1.2 ≤ p.1.1 - q.1.1 := k
    have n := dist_nonneg (x := p.1.2) (y := q.1.2)
    have n' := dist_nonneg (x := q.1.2) (y := p.1.2)
    exact Subtype.ext (Prod.ext (by linarith) (dist_le_zero.mp (by linarith)))

theorem le_iff {p q : Event I X} : p ≤ q ↔ dist p.1.2 q.1.2 ≤ q.1.1 - p.1.1 := Iff.rfl

theorem time {p q : Event I X} (h : p < q) : p.1.1 < q.1.1 := by
  by_contra no
  push_neg at no
  have l : dist p.1.2 q.1.2 ≤ q.1.1 - p.1.1 := h.le
  exact not_le_of_gt h (by show dist q.1.2 p.1.2 ≤ p.1.1 - q.1.1; rw [dist_comm]; linarith)

/-- What happens at one place influences what happens there later. -/
theorem stay {p q : Event I X} (h : p.1.1 < q.1.1) (e : p.1.2 = q.1.2) : p < q :=
  lt_of_le_of_ne (show dist p.1.2 q.1.2 ≤ q.1.1 - p.1.1 by rw [e, dist_self]; linarith) fun e => h.ne (congrArg (fun p : Event I X => p.1.1) e)

/-- `T` changes from place to place at most `k` times as fast as light. -/
def Slope (k : ℝ) (T : X → ℝ) : Prop := ∀ x y, T x - T y ≤ k * dist x y

/-- **A moment**: a time at every place, such that no light gets from one place at this moment to another place at this moment. Far away the time is `o`. -/
def Cut (I : Set ℝ) (o : ℝ) (X : Type*) [MetricSpace X] := {T : X → ℝ // (∀ x, T x ∈ I) ∧ (∃ k, 0 ≤ k ∧ k < 1 ∧ Slope k T) ∧ ∃ K, IsCompact K ∧ ∀ x ∉ K, T x = o}

theorem Slope.mono {k l : ℝ} {T : X → ℝ} (h : Slope k T) (l' : k ≤ l) : Slope l T := fun x y => (h x y).trans (mul_le_mul_of_nonneg_right l' dist_nonneg)

theorem Slope.sup {k : ℝ} {T U : X → ℝ} (h : Slope k T) (g : Slope k U) : Slope k fun x => max (T x) (U x) := fun x y => by
  show max (T x) (U x) - max (T y) (U y) ≤ k * dist x y
  rcases max_cases (T x) (U x) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · linarith [h x y, le_max_left (T y) (U y)]
  · linarith [g x y, le_max_right (T y) (U y)]

theorem Slope.inf {k : ℝ} {T U : X → ℝ} (h : Slope k T) (g : Slope k U) : Slope k fun x => min (T x) (U x) := fun x y => by
  show min (T x) (U x) - min (T y) (U y) ≤ k * dist x y
  rcases min_cases (T y) (U y) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · linarith [h x y, min_le_left (T x) (U x)]
  · linarith [g x y, min_le_right (T x) (U x)]

theorem slope_up {k : ℝ} (c : ℝ) (o : X) (hk : 0 ≤ k) : Slope k fun x => c + k * dist x o := fun x y => by
  show c + k * dist x o - (c + k * dist y o) ≤ k * dist x y
  nlinarith [dist_triangle x y o]

theorem slope_down {k : ℝ} (c : ℝ) (o : X) (hk : 0 ≤ k) : Slope k fun x => c - k * dist x o := fun x y => by
  show c - k * dist x o - (c - k * dist y o) ≤ k * dist x y
  nlinarith [dist_triangle y x o, dist_comm x y]

theorem slope_const {k : ℝ} (c : ℝ) (hk : 0 ≤ k) : Slope k fun _ : X => c := fun x y => by
  show c - c ≤ k * dist x y
  rw [sub_self]; exact mul_nonneg hk dist_nonneg

theorem Cut.cont (T : Cut I o X) : Continuous T.1 := by
  obtain ⟨_, ⟨k, hk, k1, h⟩, _⟩ := T.2
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h₁ := h x y
  have h₂ := h y x
  rw [dist_comm x y] at h₁
  have : k * dist y x ≤ dist y x := by nlinarith [dist_nonneg (x := y) (y := x)]
  constructor <;> linarith

/-- The events up to a moment. -/
def upto (T : Cut I o X) : Set (Event I X) := {e | e.1.1 ≤ T.1 e.1.2}

/-- Near an event other times at its place are events too. -/
theorem beside (hI : IsOpen I) (e : Event I X) : ∃ f : ℝ → Event I X, Tendsto f (𝓝 e.1.1) (𝓝 e) ∧ (∀ s, (f s).1.2 = e.1.2) ∧ ∀ᶠ s in 𝓝 e.1.1, (f s).1.1 = s := by
  classical
  have near : ∀ᶠ s in 𝓝 e.1.1, s ∈ I := hI.mem_nhds e.2
  refine ⟨fun s => if h : s ∈ I then ⟨(s, e.1.2), h⟩ else e, ?_, fun s => ?_, ?_⟩
  · rw [tendsto_subtype_rng]
    refine Tendsto.congr' ?_ ((Continuous.prodMk_left e.1.2).tendsto e.1.1)
    filter_upwards [near] with s hs
    simp only [hs, dif_pos]
  · by_cases h : s ∈ I
    · simp only [h, dif_pos]
    · simp only [h, dif_neg, not_false_iff]
  · filter_upwards [near] with s hs
    simp only [hs, dif_pos]

theorem inside (hI : IsOpen I) {T : Cut I o X} {e : Event I X} : e ∈ interior (upto T) ↔ e.1.1 < T.1 e.1.2 := by
  constructor
  · intro h
    obtain ⟨f, c, place, clock⟩ := beside hI e
    obtain ⟨s, h₁, h₂, h₃⟩ := ((frequently_gt_nhds e.1.1).and_eventually ((c.eventually (mem_interior_iff_mem_nhds.mp h)).and clock)).exists
    have h₂ : (f s).1.1 ≤ T.1 (f s).1.2 := h₂
    rw [place, h₃] at h₂
    exact lt_of_lt_of_le h₁ h₂
  · exact fun h => interior_maximal (t := {x : Event I X | x.1.1 < T.1 x.1.2}) (fun x hx => le_of_lt (show x.1.1 < T.1 x.1.2 from hx)) (isOpen_lt (continuous_fst.comp continuous_subtype_val) (T.cont.comp (continuous_snd.comp continuous_subtype_val))) h

theorem nowhere {T U : Cut I o X} : upto T ⊆ upto U ↔ ∀ x, T.1 x ≤ U.1 x :=
  ⟨fun h x => h (show (⟨(T.1 x, x), T.2.1 x⟩ : Event I X) ∈ upto T from le_refl (T.1 x)), fun h e he => (show e.1.1 ≤ T.1 e.1.2 from he).trans (h e.1.2)⟩

/-- Of two moments the later one at every place is a moment. -/
def later (T U : Cut I o X) : Cut I o X := ⟨fun x => max (T.1 x) (U.1 x), by
  obtain ⟨m, ⟨k, hk, k1, h⟩, K, cK, hK⟩ := T.2
  obtain ⟨n, ⟨l, hl, l1, g⟩, L, cL, hL⟩ := U.2
  refine ⟨fun x => ?_, ⟨max k l, le_max_of_le_left hk, max_lt k1 l1, (h.mono (le_max_left k l)).sup (g.mono (le_max_right k l))⟩, K ∪ L, cK.union cL, fun x hx => ?_⟩
  · show max (T.1 x) (U.1 x) ∈ I
    rcases max_choice (T.1 x) (U.1 x) with e | e <;> rw [e]
    exacts [m x, n x]
  · show max (T.1 x) (U.1 x) = o
    rw [hK x fun k => hx (Or.inl k), hL x fun k => hx (Or.inr k), max_self]⟩

def sooner (T U : Cut I o X) : Cut I o X := ⟨fun x => min (T.1 x) (U.1 x), by
  obtain ⟨m, ⟨k, hk, k1, h⟩, K, cK, hK⟩ := T.2
  obtain ⟨n, ⟨l, hl, l1, g⟩, L, cL, hL⟩ := U.2
  refine ⟨fun x => ?_, ⟨max k l, le_max_of_le_left hk, max_lt k1 l1, (h.mono (le_max_left k l)).inf (g.mono (le_max_right k l))⟩, K ∪ L, cK.union cL, fun x hx => ?_⟩
  · show min (T.1 x) (U.1 x) ∈ I
    rcases min_choice (T.1 x) (U.1 x) with e | e <;> rw [e]
    exacts [m x, n x]
  · show min (T.1 x) (U.1 x) = o
    rw [hK x fun k => hx (Or.inl k), hL x fun k => hx (Or.inr k), min_self]⟩

/-- **Enough moments.** Close above and close below every moment there is one with a name. This holds for all moments, and for the smooth ones. -/
structure Fine (T : R → Cut I o X) : Prop where
  above : ∀ (U : Cut I o X) (δ : ℝ), 0 < δ → ∃ r, ∀ x, U.1 x ≤ (T r).1 x ∧ (T r).1 x ≤ U.1 x + δ
  below : ∀ (U : Cut I o X) (δ : ℝ), 0 < δ → ∃ r, ∀ x, U.1 x - δ ≤ (T r).1 x ∧ (T r).1 x ≤ U.1 x

theorem fine_all : Fine (id : Cut I o X → Cut I o X) where
  above := fun U _ hδ => ⟨U, fun _ => ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩⟩
  below := fun U _ hδ => ⟨U, fun _ => ⟨sub_le_self _ hδ.le, le_rfl⟩⟩

/-- If `q` cannot influence `p`, some moment comes after `p` and before `q`. -/
theorem part [ProperSpace X] (hI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (p q : Event I X) (h : ¬q ≤ p) : ∃ U : Cut I o X, p.1.1 < U.1 p.1.2 ∧ U.1 q.1.2 < q.1.1 := by
  replace h : p.1.1 - q.1.1 < dist q.1.2 p.1.2 := not_le.mp h
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp hI _ p.2
  obtain ⟨ε', ε0', hε'⟩ := Metric.isOpen_iff.mp hI _ q.2
  set d := dist q.1.2 p.1.2
  have d0 : 0 ≤ d := dist_nonneg
  set δ := min ((d - (p.1.1 - q.1.1)) / 4) (min (ε / 2) (ε' / 2)) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have δ1 : δ ≤ (d - (p.1.1 - q.1.1)) / 4 := min_le_left _ _
  have δ2 : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ ε' / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have pI : p.1.1 + δ ∈ I := hε (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos δ0]; linarith)
  have qI : q.1.1 - δ ∈ I := hε' (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos δ0]; linarith)
  -- The slope `k` is a little less than that of light.
  set k := 1 - δ / (d + 1 + δ) with hk
  have pos : 0 < d + 1 + δ := by linarith
  have f0 : 0 < δ / (d + 1 + δ) := by positivity
  have f1 : δ / (d + 1 + δ) < 1 := by rw [div_lt_one pos]; linarith
  have fd : δ / (d + 1 + δ) * d ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pos]
    nlinarith
  have k0 : 0 < k := by rw [hk]; linarith
  have kd : d - δ ≤ k * d := by rw [hk, sub_mul, one_mul]; linarith
  refine ⟨⟨fun z => max ((p.1.1 + δ) - k * dist z p.1.2) (min ((q.1.1 - δ) + k * dist z q.1.2) o), fun z => ?_, ⟨k, k0.le, by rw [hk]; linarith, (slope_down _ _ k0.le).sup ((slope_up _ _ k0.le).inf (slope_const o k0.le))⟩, Metric.closedBall p.1.2 ((p.1.1 + δ - o) / k) ∪ Metric.closedBall q.1.2 ((o - (q.1.1 - δ)) / k), (isCompact_closedBall _ _).union (isCompact_closedBall _ _), fun z hz => ?_⟩, ?_, ?_⟩
  · -- The time stays between times of events.
    show max ((p.1.1 + δ) - k * dist z p.1.2) (min ((q.1.1 - δ) + k * dist z q.1.2) o) ∈ I
    have a₁ : 0 ≤ k * dist z p.1.2 := mul_nonneg k0.le dist_nonneg
    have a₂ : 0 ≤ k * dist z q.1.2 := mul_nonneg k0.le dist_nonneg
    have low : min (q.1.1 - δ) o ≤ max ((p.1.1 + δ) - k * dist z p.1.2) (min ((q.1.1 - δ) + k * dist z q.1.2) o) := le_max_of_le_right (min_le_min_right _ (by linarith))
    have high : max ((p.1.1 + δ) - k * dist z p.1.2) (min ((q.1.1 - δ) + k * dist z q.1.2) o) ≤ max (p.1.1 + δ) o := max_le_max (by linarith) (min_le_right _ _)
    refine cI.out ?_ ?_ ⟨low, high⟩
    · rcases min_choice (q.1.1 - δ) o with e | e <;> rw [e]
      exacts [qI, ho]
    · rcases max_choice (p.1.1 + δ) o with e | e <;> rw [e]
      exacts [pI, ho]
  · have h₁ : (p.1.1 + δ - o) / k < dist z p.1.2 := not_le.mp fun l => hz (Or.inl l)
    have h₂ : (o - (q.1.1 - δ)) / k < dist z q.1.2 := not_le.mp fun l => hz (Or.inr l)
    rw [div_lt_iff₀ k0, mul_comm] at h₁ h₂
    show max ((p.1.1 + δ) - k * dist z p.1.2) (min ((q.1.1 - δ) + k * dist z q.1.2) o) = o
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · show p.1.1 < max ((p.1.1 + δ) - k * dist p.1.2 p.1.2) _
    rw [dist_self, mul_zero, sub_zero]
    exact lt_max_of_lt_left (by linarith)
  · show max ((p.1.1 + δ) - k * d) (min ((q.1.1 - δ) + k * dist q.1.2 q.1.2) o) < q.1.1
    rw [dist_self, mul_zero, add_zero]
    refine max_lt (by linarith) (min_lt_of_left_lt (by linarith))

/-- **These universes fit.** The moments of a static or evenly expanding universe have all the properties that are used, whatever the curvature of space is, if space is open and if it is closed. -/
theorem moments [ProperSpace X] (hI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) {T : R → Cut I o X} (f : Fine T) : Moments fun r => upto (T r) where
  closed := fun r => isClosed_le (continuous_fst.comp continuous_subtype_val) ((T r).cont.comp (continuous_snd.comp continuous_subtype_val))
  strict := fun r p q hp l => by
    refine (inside hI).mpr ?_
    have hp : p.1.1 ≤ (T r).1 p.1.2 := hp
    have l' : dist q.1.2 p.1.2 ≤ p.1.1 - q.1.1 := l.le
    obtain ⟨_, ⟨k, hk, k1, h⟩, _⟩ := (T r).2
    have := h p.1.2 q.1.2
    rw [dist_comm] at this
    rcases (dist_nonneg (x := q.1.2) (y := p.1.2)).eq_or_lt with e | e
    · have t := time l
      rw [← e, mul_zero] at this
      linarith
    · nlinarith
  join := fun p a b ha hb => by
    have ha : (T a).1 p.1.2 < p.1.1 := not_le.mp ha
    have hb : (T b).1 p.1.2 < p.1.1 := not_le.mp hb
    obtain ⟨c, hc⟩ := f.above (later (T a) (T b)) ((p.1.1 - max ((T a).1 p.1.2) ((T b).1 p.1.2)) / 2) (by linarith [max_lt ha hb])
    refine ⟨c, fun no => ?_, nowhere.mpr fun x => (le_max_left _ _).trans (hc x).1, nowhere.mpr fun x => (le_max_right _ _).trans (hc x).1⟩
    have := (hc p.1.2).2
    have e : (later (T a) (T b)).1 p.1.2 = max ((T a).1 p.1.2) ((T b).1 p.1.2) := rfl
    rw [e] at this
    have no : p.1.1 ≤ (T c).1 p.1.2 := no
    linarith [max_lt ha hb]
  meet := fun p a b ha hb => by
    have ha := (inside hI).mp ha
    have hb := (inside hI).mp hb
    obtain ⟨c, hc⟩ := f.below (Even.sooner (T a) (T b)) ((min ((T a).1 p.1.2) ((T b).1 p.1.2) - p.1.1) / 2) (by linarith [lt_min ha hb])
    refine ⟨c, (inside hI).mpr ?_, nowhere.mpr fun x => (hc x).2.trans (min_le_left _ _), nowhere.mpr fun x => (hc x).2.trans (min_le_right _ _)⟩
    have := (hc p.1.2).1
    have e : (Even.sooner (T a) (T b)).1 p.1.2 = min ((T a).1 p.1.2) ((T b).1 p.1.2) := rfl
    rw [e] at this
    linarith [lt_min ha hb]
  compact := fun a b => by
    obtain ⟨ma, _, K, cK, hK⟩ := (T a).2
    obtain ⟨mb, _, L, cL, hL⟩ := (T b).2
    rcases (K ∪ L).eq_empty_or_nonempty with em | ne
    · -- The two moments agree everywhere.
      have : upto (T b) \ upto (T a) = ∅ := by
        refine eq_empty_of_forall_notMem fun e he => he.2 ?_
        have h₁ : e.1.1 ≤ (T b).1 e.1.2 := he.1
        rw [hL _ fun k => (em ▸ (Or.inr k : e.1.2 ∈ K ∪ L) : e.1.2 ∈ (∅ : Set X))] at h₁
        show e.1.1 ≤ (T a).1 e.1.2
        rwa [hK _ fun k => (em ▸ (Or.inl k : e.1.2 ∈ K ∪ L) : e.1.2 ∈ (∅ : Set X))]
      rw [this, closure_empty]; exact isCompact_empty
    obtain ⟨u, _, hu⟩ := (cK.union cL).exists_isMinOn ne (T a).cont.continuousOn
    obtain ⟨v, _, hv⟩ := (cK.union cL).exists_isMaxOn ne (T b).cont.continuousOn
    have box : IsCompact ((Subtype.val : Event I X → ℝ × X) ⁻¹' (Icc ((T a).1 u) ((T b).1 v) ×ˢ (K ∪ L))) :=
      (IsInducing.subtypeVal.isCompact_preimage_iff (K := Icc ((T a).1 u) ((T b).1 v) ×ˢ (K ∪ L)) fun e he => ⟨⟨e, cI.out (ma u) (mb v) he.1⟩, rfl⟩).mpr (isCompact_Icc.prod (cK.union cL))
    refine box.closure_of_subset fun e he => ?_
    have h₁ : e.1.1 ≤ (T b).1 e.1.2 := he.1
    have h₂ : (T a).1 e.1.2 < e.1.1 := not_le.mp he.2
    have mem : e.1.2 ∈ K ∪ L := by
      by_contra no
      rw [hK _ fun k => no (Or.inl k)] at h₂
      rw [hL _ fun k => no (Or.inr k)] at h₁
      linarith
    exact ⟨⟨(hu mem).trans h₂.le, h₁.trans (hv mem)⟩, mem⟩
  part := fun p q h => by
    obtain ⟨U, h₁, h₂⟩ := Even.part hI cI ho p q h
    clear h
    obtain ⟨c, hc⟩ := f.above U ((q.1.1 - U.1 q.1.2) / 2) (by linarith)
    refine ⟨c, (inside hI).mpr (h₁.trans_le (hc _).1), fun no => ?_⟩
    have no : q.1.1 ≤ (T c).1 q.1.2 := no
    linarith [(hc q.1.2).2]
  later := fun p => by
    obtain ⟨g, c, place, clock⟩ := beside hI p
    refine mem_closure_of_tendsto (c.mono_left nhdsWithin_le_nhds : Tendsto g (𝓝[>] p.1.1) (𝓝 p)) ?_
    filter_upwards [self_mem_nhdsWithin, clock.filter_mono nhdsWithin_le_nhds] with s hs e
    exact stay (by rw [e]; exact hs) (place s).symm
  sooner := fun p => by
    obtain ⟨g, c, place, clock⟩ := beside hI p
    refine mem_closure_of_tendsto (c.mono_left nhdsWithin_le_nhds : Tendsto g (𝓝[<] p.1.1) (𝓝 p)) ?_
    filter_upwards [self_mem_nhdsWithin, clock.filter_mono nhdsWithin_le_nhds] with s hs e
    exact stay (by rw [e]; exact hs) (place s)

/-- **With light, time can go on near one event alone.** -/
theorem nudges [ProperSpace X] (cI : I.OrdConnected) {T : R → Cut I o X} (f : Fine T) : Nudges fun r => upto (T r) := fun a x hx => by
  have hx : (T a).1 x.1.2 < x.1.1 := not_le.mp hx
  obtain ⟨m, ⟨k, hk, k1, h⟩, K, cK, hK⟩ := (T a).2
  set g := x.1.1 - (T a).1 x.1.2 with hg
  have g0 : 0 < g := by rw [hg]; linarith
  -- The moment `a`, later by a small tent around the place of `x`.
  set l := (1 - k) / 2 with hl
  have l0 : 0 < l := by rw [hl]; linarith
  have l1 : l ≤ 1 := by rw [hl]; linarith
  set r := g / 3 with hr
  have r0 : 0 < r := by rw [hr]; positivity
  let H : X → ℝ := fun z => max (l * r - l * dist z x.1.2) 0
  have sH : Slope l H := (slope_down _ _ l0.le).sup (slope_const 0 l0.le)
  have out : ∀ z, r ≤ dist z x.1.2 → H z = 0 := fun z hz => max_eq_right (by nlinarith)
  have hH : ∀ z, H z ≤ l * r := fun z => max_le (by nlinarith [dist_nonneg (x := z) (y := x.1.2)]) (by positivity)
  have top : H x.1.2 = l * r := by
    show max (l * r - l * dist x.1.2 x.1.2) 0 = l * r
    rw [dist_self, mul_zero, sub_zero, max_eq_left (by positivity)]
  have hgr : x.1.1 = (T a).1 x.1.2 + 3 * r := by rw [hr, hg]; ring
  have lr : l * r ≤ r := by nlinarith
  -- Under the tent everything can influence `x`.
  have under : ∀ z, dist z x.1.2 < r → (T a).1 z + H z ≤ x.1.1 - r := fun z near => by
    have h₃ := h z x.1.2
    have h₄ : k * dist z x.1.2 ≤ r := by nlinarith [dist_nonneg (x := z) (y := x.1.2)]
    linarith [hH z]
  let U : Cut I o X := ⟨fun z => (T a).1 z + H z, fun z => by
    show (T a).1 z + H z ∈ I
    rcases lt_or_ge (dist z x.1.2) r with near | far
    · exact cI.out (m z) x.2 ⟨le_add_of_nonneg_right (le_max_right _ _), by linarith [under z near]⟩
    · rw [out z far, add_zero]; exact m z, ⟨k + l, by linarith, by rw [hl]; linarith, fun y z => by
    show (T a).1 y + H y - ((T a).1 z + H z) ≤ (k + l) * dist y z
    linarith [h y z, sH y z]⟩, K ∪ Metric.closedBall x.1.2 r, cK.union (isCompact_closedBall _ _), fun z hz => by
    show (T a).1 z + H z = o
    rw [hK z fun k => hz (Or.inl k), out z (le_of_lt (not_le.mp fun k => hz (Or.inr k))), add_zero]⟩
  obtain ⟨b, hb⟩ := f.below U (l * r / 2) (by positivity)
  refine ⟨b, fun s => ?_, fun z hz => ?_⟩
  · have h₁ := nowhere.mp s x.1.2
    have h₂ : (T a).1 x.1.2 + H x.1.2 - l * r / 2 ≤ (T b).1 x.1.2 := (hb x.1.2).1
    rw [top] at h₂
    have : 0 < l * r := by positivity
    linarith
  · by_cases c : z.1.1 ≤ (T a).1 z.1.2
    · exact Or.inl c
    refine Or.inr ?_
    push_neg at c
    have h₁ : z.1.1 ≤ (T a).1 z.1.2 + H z.1.2 := (show z.1.1 ≤ (T b).1 z.1.2 from hz).trans (hb z.1.2).2
    have near : dist z.1.2 x.1.2 < r := by
      by_contra no
      rw [out _ (not_lt.mp no)] at h₁
      linarith
    show dist z.1.2 x.1.2 ≤ x.1.1 - z.1.1
    linarith [under _ near]

/-- **Two such universes whose moments have the same order are the same**, up to a map that takes light to light. It is enough to know the smooth moments. -/
theorem cuts {I' : Set ℝ} {o' : ℝ} [ProperSpace X] [ProperSpace Y] (hI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (hI' : IsOpen I') (cI' : I'.OrdConnected) (ho' : o' ∈ I') {T : R → Cut I o X} {T' : R → Cut I' o' Y} (f : Fine T) (f' : Fine T') (h : ∀ a b, (∀ x, (T a).1 x ≤ (T b).1 x) ↔ ∀ y, (T' a).1 y ≤ (T' b).1 y) :
    ∃ θ : Event I X ≃ₜ Event I' Y, (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ r p, p ∈ upto (T r) ↔ θ p ∈ upto (T' r) :=
  same (moments hI cI ho f) (moments hI' cI' ho' f') (nudges cI f) (nudges cI' f') fun a b => nowhere.trans ((h a b).trans nowhere.symm)

/-- With light, two events that influence a third one need not influence each other, if there are two places and time runs without beginning. -/
theorem light {x y : X} (ne : x ≠ y) : ¬∀ p q r : Event univ X, p ≤ r → q ≤ r → p ≤ q ∨ q ≤ p := fun all => by
  have d : 0 < dist x y := dist_pos.mpr ne
  rcases all ⟨(0, x), trivial⟩ ⟨(0, y), trivial⟩ ⟨(dist x y, x), trivial⟩ (by show dist x x ≤ dist x y - 0; rw [dist_self, sub_zero]; exact d.le) (by show dist y x ≤ dist x y - 0; rw [dist_comm, sub_zero]) with h | h
  · have h : dist x y ≤ 0 - 0 := h
    linarith
  · have h : dist y x ≤ 0 - 0 := h
    rw [dist_comm] at h
    linarith

#print axioms part
#print axioms moments
#print axioms nudges
#print axioms cuts
#print axioms light
end Even
