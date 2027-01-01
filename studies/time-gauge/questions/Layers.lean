import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Order.Hom.Basic

/- The order of its moments of time fixes a spacetime, also a curved one. A moment is a cut through the whole spacetime, and each moment is given by the events that are not later than it. Somebody knows only which moment is nowhere earlier than which other one, and not that there are events. It is shown that this fixes the events, which event can influence which, and which events are near each other. -/
namespace Layers
open Set Filter Topology

variable {R M : Type*} [TopologicalSpace M] [PartialOrder M]

/-- **The moments of a spacetime `M`.** For events `q < p` says that `q` can influence `p`. The set `P a` holds the events up to the moment `a`, those at the moment itself included.
    Two events at one moment do not influence each other (`strict`). If two moments come before `p`, some moment before `p` comes after both. If two come after `p`, some moment after `p` comes before both (`join`, `meet`). Two moments differ in a bounded part of the spacetime only (`compact`). Space itself may be open and without end. If `q` cannot influence `p`, some moment comes after `p` and before `q` (`part`). -/
structure Moments (P : R → Set M) : Prop where
  closed : ∀ a, IsClosed (P a)
  strict : ∀ a (p q : M), p ∈ P a → q < p → q ∈ interior (P a)
  join : ∀ (p : M) a b, p ∉ P a → p ∉ P b → ∃ c, p ∉ P c ∧ P a ⊆ P c ∧ P b ⊆ P c
  meet : ∀ (p : M) a b, p ∈ interior (P a) → p ∈ interior (P b) → ∃ c, p ∈ interior (P c) ∧ P c ⊆ P a ∧ P c ⊆ P b
  compact : ∀ a b, IsCompact (closure (P b \ P a))
  part : ∀ p q : M, ¬q ≤ p → ∃ a, p ∈ interior (P a) ∧ q ∉ P a
  later : ∀ p : M, p ∈ closure {q | p < q}
  sooner : ∀ p : M, p ∈ closure {q | q < p}

/-- **Time can go on near one event alone.** If `x` comes after the moment `a`, there is a moment that is later than `a` somewhere, but only among events that can influence `x`. This is so if there is light, or if there are finitely many places. The moments may all be smooth. -/
def Nudges (P : R → Set M) : Prop := ∀ (a : R) (x : M), x ∉ P a → ∃ b, ¬P b ⊆ P a ∧ ∀ z ∈ P b, z ∈ P a ∨ z ≤ x

/-- **Moments with sharp turns**, for places without number that are not joined by light. Space is closed (`bounded`). A moment may turn up and down from place to place (`turn`): if events `s n` and `r n` come near to `p`, none of the `s n` after `p` and none of the `r n` before it, then some moment comes after infinitely many `s n` and before infinitely many `r n`. -/
structure Sharp (P : R → Set M) : Prop where
  bounded : ∀ a b, IsCompact (P b \ interior (P a))
  turn : ∀ (s r : ℕ → M) (p : M), Tendsto s atTop (𝓝 p) → Tendsto r atTop (𝓝 p) → (∀ n, ¬p ≤ s n) → (∀ n, ¬r n ≤ p) → ∃ a, (∃ᶠ n in atTop, s n ∈ interior (P a)) ∧ ∃ᶠ n in atTop, r n ∉ P a
  dense : ∀ p q : M, p < q → ∃ r, p < r ∧ r < q

variable {P : R → Set M}

namespace Moments
variable (m : Moments P)
include m

theorem down {a : R} {p q : M} (h : p ∈ P a) (l : q ≤ p) : q ∈ P a := by
  rcases l.eq_or_lt with rfl | l
  · exact h
  · exact interior_subset (m.strict a p q h l)

/-- Every event comes after some moment and before another one. -/
theorem after (p : M) : ∃ a, p ∈ interior (P a) := by
  obtain ⟨q, hq⟩ : ({q | p < q} : Set M).Nonempty := closure_nonempty_iff.mp ⟨p, m.later p⟩
  obtain ⟨a, h, _⟩ := m.part p q (not_le_of_gt hq)
  exact ⟨a, h⟩

theorem before (p : M) : ∃ a, p ∉ P a := by
  obtain ⟨q, hq⟩ : ({q | q < p} : Set M).Nonempty := closure_nonempty_iff.mp ⟨p, m.sooner p⟩
  obtain ⟨a, _, h⟩ := m.part q p (not_le_of_gt hq)
  exact ⟨a, h⟩

/-- Influence passes to limits. -/
theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {s r : ι → M} {p q : M} (hs : Tendsto s l (𝓝 p)) (hr : Tendsto r l (𝓝 q)) (h : ∀ᶠ i in l, s i ≤ r i) : p ≤ q := by
  by_contra no
  obtain ⟨a, ha, hb⟩ := m.part q p no
  have e₁ := hr.eventually (isOpen_interior.mem_nhds ha)
  have e₂ := hs.eventually ((m.closed a).isOpen_compl.mem_nhds hb)
  obtain ⟨i, hi, h₁, h₂⟩ := (h.and (e₁.and e₂)).exists
  exact h₂ (m.down (interior_subset h₁) hi)

/-- The pairs of moments with the event `p` between them. -/
def Around (P : R → Set M) (p : M) : Type _ := {i : R × R // p ∈ interior (P i.1) ∧ p ∉ P i.2}

omit m in
/-- What happens between the two. -/
def region {M' : Type*} [TopologicalSpace M'] (Q : R → Set M') {p : M} (i : Around P p) : Set M' := closure (Q i.1.1 \ Q i.1.2)

/-- The region lies up to the later moment and not before the sooner one. -/
theorem region_sub {a b : R} {x : M} (h : x ∈ closure (P a \ P b)) : x ∈ P a ∧ x ∉ interior (P b) :=
  ⟨(m.closed a).closure_subset (closure_mono diff_subset h), fun k => by
    obtain ⟨y, y₁, y₂⟩ := mem_closure_iff.mp h _ isOpen_interior k
    exact y₂.2 (interior_subset y₁)⟩

theorem around (p : M) : Nonempty (Around P p) := by
  obtain ⟨a, ha⟩ := m.after p
  obtain ⟨b, hb⟩ := m.before p
  exact ⟨⟨(a, b), ha, hb⟩⟩

end Moments

section two
variable {M' : Type*} [TopologicalSpace M'] [PartialOrder M'] {Q : R → Set M'}

omit [PartialOrder M'] in
theorem directed (m : Moments P) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) (p : M) : Directed (· ⊇ ·) fun i : Moments.Around P p => Moments.region Q i := fun ⟨⟨a, b⟩, ha, hb⟩ ⟨⟨a', b'⟩, ha', hb'⟩ => by
  obtain ⟨c, hc, c₁, c₂⟩ := m.meet p a a' ha ha'
  obtain ⟨d, hd, d₁, d₂⟩ := m.join p b b' hb hb'
  exact ⟨⟨(c, d), hc, hd⟩, closure_mono (diff_subset_diff ((h _ _).mp c₁) ((h _ _).mp d₁)), closure_mono (diff_subset_diff ((h _ _).mp c₂) ((h _ _).mp d₂))⟩

/-- The event `p` of the one account **matches** the event `p'` of the other one: no moment comes clearly after one of them and clearly before the other one. -/
def Match (P : R → Set M) (Q : R → Set M') (p : M) (p' : M') : Prop := (∀ a, p ∈ interior (P a) → p' ∈ Q a) ∧ ∀ a, p' ∈ interior (Q a) → p ∈ P a

omit [PartialOrder M] [PartialOrder M'] in
theorem Match.symm {p : M} {p' : M'} (h : Match P Q p p') : Match Q P p' p := ⟨h.2, h.1⟩

/-- Every event has a match, and between any two moments around the event. -/
theorem exists_match [T2Space M'] (m : Moments P) (m' : Moments Q) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) (p : M) : ∃ p', Match P Q p p' ∧ ∀ a b, p ∈ interior (P a) → p ∉ P b → p' ∈ closure (Q a \ Q b) := by
  have := m.around p
  obtain ⟨p', hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun i : Moments.Around P p => Moments.region Q i) (directed m h p) (fun ⟨⟨a, b⟩, ha, hb⟩ => by
    obtain ⟨x, x₁, x₂⟩ := not_subset.mp (fun k => hb ((h a b).mpr k (interior_subset ha)))
    exact ⟨x, subset_closure ⟨x₁, x₂⟩⟩) (fun i => m'.compact _ _) fun i => isClosed_closure
  rw [mem_iInter] at hp
  obtain ⟨a, ha⟩ := m.after p
  obtain ⟨b, hb⟩ := m.before p
  exact ⟨p', ⟨fun c hc => (m'.region_sub (hp ⟨(c, b), hc, hb⟩)).1, fun c hc => by_contra fun no => (m'.region_sub (hp ⟨(a, c), ha, no⟩)).2 hc⟩, fun a b ha hb => hp ⟨(a, b), ha, hb⟩⟩

/-- Matches pass to limits. -/
theorem Match.limit (m : Moments P) (m' : Moments Q) {ι : Type*} {l : Filter ι} [l.NeBot] {s : ι → M} {s' : ι → M'} {p : M} {p' : M'} (hs : Tendsto s l (𝓝 p)) (hs' : Tendsto s' l (𝓝 p')) (h : ∀ i, Match P Q (s i) (s' i)) : Match P Q p p' :=
  ⟨fun a ha => (m'.closed a).mem_of_tendsto hs' ((hs.eventually (isOpen_interior.mem_nhds ha)).mono fun i hi => (h i).1 a hi),
   fun a ha => (m.closed a).mem_of_tendsto hs ((hs'.eventually (isOpen_interior.mem_nhds ha)).mono fun i hi => (h i).2 a hi)⟩

/-- Matches keep influence. -/
theorem Match.mono (m : Moments P) (m' : Moments Q) {p q : M} {p' q' : M'} (hp : Match P Q p p') (hq : Match P Q q q') (l : p < q) : p' ≤ q' := by
  by_contra no
  obtain ⟨a, ha, hb⟩ := m'.part q' p' no
  exact hb (hp.1 a (m.strict a q p (hq.2 a ha) l))

/-- **An event has one match only**, if the moments can go on near one event alone. -/
theorem one_match (m : Moments P) (m' : Moments Q) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) (n' : Nudges Q) {p : M} {p' q' : M'} (hp : Match P Q p p') (hq : Match P Q p q') : p' = q' := by
  have key : ∀ w x, Match P Q p w → Match P Q p x → x ≤ w := fun w x hw hx => by
    by_contra no
    -- A moment `c` between the two. In the other spacetime it goes through `p`.
    obtain ⟨c, c₁, c₂⟩ := m'.part w x no
    have pc : p ∈ P c := hw.2 c c₁
    -- A moment `e` that goes on from there, but only before `x`.
    obtain ⟨e, e₁, e₂⟩ := n' c x c₂
    obtain ⟨y, y₁, y₂⟩ := not_subset.mp fun k => e₁ ((h e c).mp k)
    obtain ⟨g, g₁, g₂⟩ := m.part p y fun l => y₂ (m.down pc l)
    obtain ⟨d, d₀, d₁, d₂⟩ := m.join y c g y₂ g₂
    have xd : x ∈ Q d := hx.1 d (interior_mono d₂ g₁)
    refine d₀ ((h e d).mpr (fun z hz => ?_) y₁)
    rcases e₂ z hz with k | k
    · exact (h c d).mp d₁ k
    · exact m'.down xd k
  exact le_antisymm (key _ _ hq hp) (key _ _ hp hq)

/-- What matches events near `p` is near the match of `p`, if every event has one match only. -/
theorem steady [T2Space M'] (m : Moments P) (m' : Moments Q) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) (one : ∀ p p' q', Match P Q p p' → Match P Q p q' → p' = q') {θ : M → M'} (hθ : ∀ p, Match P Q p (θ p)) : Continuous θ := continuous_iff_continuousAt.mpr fun p => by
  obtain ⟨a, ha⟩ := m.after p
  obtain ⟨b, hb⟩ := m.before p
  refine (m'.compact b a).tendsto_nhds_of_unique_mapClusterPt ?_ fun y _ hy => one p _ _ ?_ (hθ p)
  · filter_upwards [isOpen_interior.mem_nhds ha, (m.closed b).isOpen_compl.mem_nhds hb] with q h₁ h₂
    obtain ⟨q', k₁, k₂⟩ := exists_match m m' h q
    rw [one q _ _ (hθ q) k₁]
    exact k₂ a b h₁ h₂
  · obtain ⟨U, hU, t⟩ := mapClusterPt_iff_ultrafilter.mp hy
    exact Match.limit m m' (l := (U : Filter M)) (s := id) (tendsto_id.mono_left hU) t hθ

/-- If matches are unique both ways, the two spacetimes are the same. -/
theorem same_of_one [T2Space M] [T2Space M'] (m : Moments P) (m' : Moments Q) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) (u : ∀ p p' q', Match P Q p p' → Match P Q p q' → p' = q') (u' : ∀ p p' q', Match Q P p p' → Match Q P p q' → p' = q') :
    ∃ θ : M ≃ₜ M', (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ a p, p ∈ P a ↔ θ p ∈ Q a := by
  have h' : ∀ a b, Q a ⊆ Q b ↔ P a ⊆ P b := fun a b => (h a b).symm
  choose θ hθ' using exists_match m m' h
  choose η hη' using exists_match m' m h'
  have hθ := fun p => (hθ' p).1
  have hη := fun p => (hη' p).1
  have one : ∀ p q', Match P Q p q' → q' = θ p := fun p q' hq => u p _ _ hq (hθ p)
  have one' : ∀ p' q, Match Q P p' q → q = η p' := fun p' q hq => u' p' _ _ hq (hη p')
  have ct : Continuous θ := steady m m' h u hθ
  have cη : Continuous η := steady m' m h' u' hη
  have mono : ∀ p q, p ≤ q → θ p ≤ θ q := fun p q l => by
    rcases l.eq_or_lt with rfl | l
    · exact le_rfl
    · exact Match.mono m m' (hθ p) (hθ q) l
  have mono' : ∀ p q, p ≤ q → η p ≤ η q := fun p q l => by
    rcases l.eq_or_lt with rfl | l
    · exact le_rfl
    · exact Match.mono m' m (hη p) (hη q) l
  have li : ∀ p, η (θ p) = p := fun p => (one' _ _ (hθ p).symm).symm
  have ri : ∀ p, θ (η p) = p := fun p => (one _ _ (hη p).symm).symm
  have mem : ∀ a p, p ∈ P a → θ p ∈ Q a := fun a p hp => by
    have : (𝓝[{q | q < p}] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (m.sooner p)
    exact (m'.closed a).mem_of_tendsto (ct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto θ (𝓝[{q | q < p}] p) _) (eventually_nhdsWithin_of_forall fun q hq => (hθ q).1 a (m.strict a p q hp hq))
  have mem' : ∀ a p, p ∈ Q a → η p ∈ P a := fun a p hp => by
    have : (𝓝[{q | q < p}] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (m'.sooner p)
    exact (m.closed a).mem_of_tendsto (cη.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto η (𝓝[{q | q < p}] p) _) (eventually_nhdsWithin_of_forall fun q hq => (hη q).1 a (m'.strict a p q hp hq))
  exact ⟨⟨⟨θ, η, li, ri⟩, ct, cη⟩, fun p q => ⟨mono p q, fun l => by have : η (θ p) ≤ η (θ q) := mono' _ _ l; rwa [li, li] at this⟩, fun a p => ⟨mem a p, fun k => by have : η (θ p) ∈ P a := mem' _ _ k; rwa [li] at this⟩⟩

/-- **The order of its moments fixes a spacetime.** Let two spacetimes both have moments with the names `R`, and let the moments be able to go on near one event alone. Let the moment `a` be nowhere later than `b` in the one if and only if it is so in the other one. Then the two spacetimes are the same: there is a one-to-one map `θ` between their events that takes near events to near ones, both ways, that keeps which event can influence which, and that takes every moment to the moment with the same name. The spacetimes may be curved, space may be open, and the moments may be the smooth ones only. -/
theorem same [T2Space M] [T2Space M'] (m : Moments P) (m' : Moments Q) (n : Nudges P) (n' : Nudges Q) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) :
    ∃ θ : M ≃ₜ M', (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ a p, p ∈ P a ↔ θ p ∈ Q a :=
  same_of_one m m' h (fun _ _ _ => one_match m m' h n') fun _ _ _ => one_match m' m (fun a b => (h a b).symm) n

/-- **Light, or places that are alone.** Let the moments of `M` be able to go on near one event alone. If in `M'` two events that influence a third one always influence each other, as for separate places, then this is so in `M` too. So one order of moments does not fit both separate places and light. -/
theorem alone [T2Space M'] (m : Moments P) (m' : Moments Q) (n : Nudges P) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) (rows : ∀ p q r : M', p ≤ r → q ≤ r → p ≤ q ∨ q ≤ p) (p q r : M) (pr : p ≤ r) (qr : q ≤ r) : p ≤ q ∨ q ≤ p := by
  have h' : ∀ a b, Q a ⊆ Q b ↔ P a ⊆ P b := fun a b => (h a b).symm
  rcases pr.eq_or_lt with rfl | pr
  · exact Or.inr qr
  rcases qr.eq_or_lt with rfl | qr
  · exact Or.inl pr.le
  obtain ⟨p', hp, -⟩ := exists_match m m' h p
  obtain ⟨q', hq, -⟩ := exists_match m m' h q
  obtain ⟨r', hr, -⟩ := exists_match m m' h r
  rcases rows p' q' r' (Match.mono m m' hp hr pr) (Match.mono m m' hq hr qr) with l | l <;> rcases l.eq_or_lt with e | l
  · exact Or.inl (one_match m' m h' n hp.symm (e ▸ hq.symm)).le
  · exact Or.inl (Match.mono m' m hp.symm hq.symm l)
  · exact Or.inr (one_match m' m h' n hq.symm (e ▸ hp.symm)).le
  · exact Or.inr (Match.mono m' m hq.symm hp.symm l)

section sharp
/- Moments with sharp turns, for places without number that light does not join. -/

/-- What matches events near `p` stays in a bounded part. -/
theorem bounded (m : Moments P) (s' : Sharp Q) {ι : Type*} {l : Filter ι} {s : ι → M} {t : ι → M'} {p : M} (hs : Tendsto s l (𝓝 p)) (h : ∀ i, Match P Q (s i) (t i)) : ∃ K, IsCompact K ∧ ∀ᶠ i in l, t i ∈ K := by
  obtain ⟨a, ha⟩ := m.after p
  obtain ⟨b, hb⟩ := m.before p
  refine ⟨_, s'.bounded b a, ?_⟩
  filter_upwards [hs.eventually (isOpen_interior.mem_nhds ha), hs.eventually ((m.closed b).isOpen_compl.mem_nhds hb)] with i h₁ h₂
  exact ⟨(h i).1 a h₁, fun k => h₂ ((h i).2 b k)⟩

/-- If only `p'` matches `p`, then what matches events near `p` is near `p'`. -/
theorem near (m : Moments P) (m' : Moments Q) (k' : Sharp Q) {ι : Type*} {l : Filter ι} {s : ι → M} {s' : ι → M'} {p : M} {p' : M'} (hs : Tendsto s l (𝓝 p)) (h : ∀ i, Match P Q (s i) (s' i)) (one : ∀ q', Match P Q p q' → q' = p') : Tendsto s' l (𝓝 p') := by
  obtain ⟨K, hK, ev⟩ := bounded m k' hs h
  refine hK.tendsto_nhds_of_unique_mapClusterPt ev fun y _ hy => one y ?_
  obtain ⟨U, hU, t⟩ := mapClusterPt_iff_ultrafilter.mp hy
  exact Match.limit m m' (hs.mono_left hU) t h

/-- Near every event there are two moments that differ only near it. -/
theorem bump [T2Space M] (m : Moments P) {p : M} {U : Set M} (hU : U ∈ 𝓝 p) : ∃ a b, p ∈ interior (P a) ∧ p ∉ P b ∧ P a \ P b ⊆ U := by
  have := m.around p
  obtain ⟨⟨⟨a, b⟩, ha, hb⟩, h⟩ := exists_subset_nhds_of_isCompact' (V := fun i : Moments.Around P p => Moments.region P i) (directed m (fun _ _ => Iff.rfl) p) (fun i => m.compact _ _) (fun i => isClosed_closure) (U := U) fun x hx => by
    rw [mem_iInter] at hx
    have e : x = p := by
      obtain ⟨a, ha⟩ := m.after p
      obtain ⟨b, hb⟩ := m.before p
      refine le_antisymm ?_ ?_ <;> by_contra no
      · obtain ⟨c, h₁, h₂⟩ := m.part p x no
        exact h₂ (m.region_sub (hx ⟨(c, b), h₁, hb⟩)).1
      · obtain ⟨c, h₁, h₂⟩ := m.part x p no
        exact (m.region_sub (hx ⟨(a, c), ha, h₂⟩)).2 h₁
    rwa [e]
  exact ⟨a, b, ha, hb, fun x hx => h (subset_closure hx)⟩

/-- No open part of the one spacetime is a single event of the other one. -/
theorem not_open [T2Space M] [T2Space M'] (m : Moments P) (m' : Moments Q) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) {p : M} {U : Set M'} (hU : IsOpen U) {u : M'} (hu : u ∈ U) (all : ∀ u' ∈ U, ∀ q, Match P Q q u' → q = p) : False := by
  have one : ∀ u' ∈ U, Match P Q p u' := fun u' hu' => by
    obtain ⟨q, hq, -⟩ := exists_match m' m (fun a b => (h a b).symm) u'
    have := all u' hu' q hq.symm
    rw [← this]; exact hq.symm
  obtain ⟨u₁, h₁, l₁⟩ := mem_closure_iff.mp (m'.later u) U hU hu
  obtain ⟨u₂, h₂, l₂⟩ := mem_closure_iff.mp (m'.later u₁) U hU h₁
  have cl : IsClosed {x : M' | x ≤ u₁} := isClosed_iff_frequently.mpr fun x hx => by
    by_contra no
    obtain ⟨a, ha, hb⟩ := m'.part u₁ x no
    obtain ⟨y, y₁, y₂⟩ := (hx.and_eventually ((m'.closed a).isOpen_compl.mem_nhds hb)).exists
    exact y₂ (m'.down (interior_subset ha) y₁)
  obtain ⟨d, c, hd, hc, s⟩ := bump m' (p := u₂) (U := U ∩ {x : M' | x ≤ u₁}ᶜ) ((hU.inter cl.isOpen_compl).mem_nhds ⟨h₂, not_le_of_gt l₂⟩)
  have pc : p ∈ P c := by
    refine (one u hu).2 c (m'.strict c u₁ u ?_ l₁)
    by_contra no
    exact (s ⟨m'.down (interior_subset hd) (le_of_lt l₂), no⟩).2 le_rfl
  obtain ⟨x, x₁, x₂⟩ := not_subset.mp fun k => hc ((h d c).mp k (interior_subset hd))
  obtain ⟨g, g₁, g₂⟩ := m.part p x fun l => x₂ (m.down pc l)
  obtain ⟨e, e₀, e₁, e₂⟩ := m.join x c g x₂ g₂
  have : Q d ⊆ Q e := fun y hy => by
    by_cases k : y ∈ Q c
    · exact (h c e).mp e₁ k
    · exact (h g e).mp e₂ ((one y (s ⟨hy, k⟩).1).1 g g₁)
  exact e₀ ((h d e).mpr this x₁)

/-- An event does not match two events one of which can influence the other one. -/
theorem not_chain [T2Space M] [T2Space M'] [FirstCountableTopology M'] (m : Moments P) (m' : Moments Q) (k : Sharp P) (k' : Sharp Q) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) {p : M} {p' q' : M'} (hp : Match P Q p p') (hq : Match P Q p q') : ¬p' < q' := fun l => by
  obtain ⟨r', l₁, l₂⟩ := k'.dense p' q' l
  obtain ⟨s', l₃, l₄⟩ := k'.dense r' q' l₂
  have only : ∀ z', p' < z' → z' < q' → ∀ z, Match P Q z z' → z = p := fun z' a b z hz => le_antisymm (Match.mono m' m hz.symm hq.symm b) (Match.mono m' m hp.symm hz.symm a)
  -- Near an event in between there are events that match others than `p`.
  have others : ∀ z', p' < z' → z' < q' → ∃ᶠ u' in 𝓝 z', ∃ z, Match P Q z u' ∧ z ≠ p := fun z' a b no => by
    obtain ⟨U, hU, oU, zU⟩ := eventually_nhds_iff.mp no
    exact not_open m m' h oU zU fun u' hu' q hq => by_contra fun ne => hU u' hu' ⟨q, hq, ne⟩
  obtain ⟨b, b₁, b₂⟩ := m'.part s' q' (not_le_of_gt l₄)
  obtain ⟨a, a₁, a₂⟩ := m'.part p' r' (not_le_of_gt l₁)
  have pb : p ∉ interior (P b) := fun k => b₂ (hq.1 b k)
  have pa : p ∈ P a := hp.2 a a₁
  obtain ⟨S, tS, hS⟩ := exists_seq_forall_of_frequently ((others s' (l₁.trans l₃) l₄).and_eventually (isOpen_interior.mem_nhds b₁))
  obtain ⟨T, tT, hT⟩ := exists_seq_forall_of_frequently ((others r' l₁ l₂).and_eventually ((m'.closed a).isOpen_compl.mem_nhds a₂))
  choose s hs using fun n => (hS n).1
  choose t ht using fun n => (hT n).1
  have cs : Tendsto s atTop (𝓝 p) := near m' m k tS (fun n => (hs n).1.symm) fun z hz => only s' (l₁.trans l₃) l₄ z hz.symm
  have ct : Tendsto t atTop (𝓝 p) := near m' m k tT (fun n => (ht n).1.symm) fun z hz => only r' l₁ l₂ z hz.symm
  obtain ⟨c, c₁, c₂⟩ := k.turn s t p cs ct
    (fun n k => pb (m.strict b (s n) p ((hs n).1.2 b (hS n).2) (lt_of_le_of_ne k (hs n).2.symm)))
    fun n k => (hT n).2 ((ht n).1.1 a (m.strict a p (t n) pa (lt_of_le_of_ne k (ht n).2)))
  have s₁ : s' ∈ Q c := (m'.closed c).mem_of_frequently_of_tendsto (c₁.mono fun n hn => (hs n).1.1 c hn) tS
  have r₁ : r' ∈ interior (Q c) := m'.strict c s' r' s₁ l₃
  obtain ⟨n, n₁, n₂⟩ := (c₂.and_eventually (tT.eventually (isOpen_interior.mem_nhds r₁))).exists
  exact n₁ ((ht n).1.2 c n₂)

/-- An event has one match only. -/
theorem one_sharp [T2Space M] [T2Space M'] [FirstCountableTopology M'] (m : Moments P) (m' : Moments Q) (k : Sharp P) (k' : Sharp Q) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) {p : M} {p' q' : M'} (hp : Match P Q p p') (hq : Match P Q p q') : p' = q' := by
  choose θ hθ' using exists_match m m' h
  have hθ := fun p => (hθ' p).1
  have ne : (𝓝[{q | p < q}] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (m.later p)
  obtain ⟨K, hK, ev⟩ := bounded m k' (l := 𝓝[{q | p < q}] p) (s := id) (tendsto_id.mono_left nhdsWithin_le_nhds) hθ
  obtain ⟨x, -, hx⟩ := hK.exists_mapClusterPt_of_frequently ev.frequently
  obtain ⟨U, hU, t⟩ := mapClusterPt_iff_ultrafilter.mp hx
  have mx : Match P Q p x := Match.limit m m' (l := (U : Filter M)) (s := id) (tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds)) t hθ
  have up : ∀ z', Match P Q p z' → z' = x := fun z' hz => by
    have : z' ≤ x := m'.limit (l := (U : Filter M)) tendsto_const_nhds t (Eventually.mono (show ∀ᶠ q in (U : Filter M), p < q from hU self_mem_nhdsWithin) fun q hq => Match.mono m m' hz (hθ q) hq)
    exact by_contra fun ne => not_chain m m' k k' h hz mx (lt_of_le_of_ne this ne)
  rw [up p' hp, up q' hq]

/-- **The order of moments with sharp turns** fixes a spacetime as well, also if light does not join its places. -/
theorem same_sharp [T2Space M] [T2Space M'] [FirstCountableTopology M] [FirstCountableTopology M'] (m : Moments P) (m' : Moments Q) (k : Sharp P) (k' : Sharp Q) (h : ∀ a b, P a ⊆ P b ↔ Q a ⊆ Q b) :
    ∃ θ : M ≃ₜ M', (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ a p, p ∈ P a ↔ θ p ∈ Q a :=
  same_of_one m m' h (fun _ _ _ => one_sharp m m' k k' h) fun _ _ _ => one_sharp m' m k' k fun a b => (h a b).symm

end sharp

/-- Other names for the moments change nothing. -/
theorem Moments.renamed {S : Type*} (m : Moments P) (φ : S ≃ R) : Moments fun s => P (φ s) where
  closed := fun a => m.closed _
  strict := fun a => m.strict _
  join := fun p a b ha hb => by
    obtain ⟨c, h⟩ := m.join p _ _ ha hb
    exact ⟨φ.symm c, by rwa [φ.apply_symm_apply]⟩
  meet := fun p a b ha hb => by
    obtain ⟨c, h⟩ := m.meet p _ _ ha hb
    exact ⟨φ.symm c, by rwa [φ.apply_symm_apply]⟩
  compact := fun a b => m.compact _ _
  part := fun p q h => by
    obtain ⟨c, h⟩ := m.part p q h
    exact ⟨φ.symm c, by rwa [φ.apply_symm_apply]⟩
  later := m.later
  sooner := m.sooner

omit [TopologicalSpace M] in
theorem Nudges.renamed {S : Type*} (n : Nudges P) (φ : S ≃ R) : Nudges fun s => P (φ s) := fun a x hx => by
  obtain ⟨c, h⟩ := n _ x hx
  exact ⟨φ.symm c, by simpa only [φ.apply_symm_apply] using h⟩

theorem Sharp.renamed {S : Type*} (k : Sharp P) (φ : S ≃ R) : Sharp fun s => P (φ s) where
  bounded := fun a b => k.bounded _ _
  turn := fun s r p hs hr h₁ h₂ => by
    obtain ⟨c, h⟩ := k.turn s r p hs hr h₁ h₂
    exact ⟨φ.symm c, by rwa [φ.apply_symm_apply]⟩
  dense := k.dense

end two

#print axioms exists_match
#print axioms one_match
#print axioms same
#print axioms alone
#print axioms not_chain
#print axioms same_sharp
end Layers
