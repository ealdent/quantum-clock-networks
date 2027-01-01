import Independent
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp

/- A curved spacetime out of bare questions. The questions are asked on some occasions, and nobody says when or where. One occasion is later than another one if the questions can be moved from the one to the other by motions whose energy has a lowest value all the way. This is the only thing that is used. The motions need not commute, their energies may depend on the time and the place, and they need not repeat. It is shown that there is at most one spacetime whose moments have this order. -/
namespace Upward
open Filter Topology Layers
open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {R Q : Type*}

/-- **`b` is later than `a`, at no place earlier.** There is a way `c` of occasions from `a` to `b`, and motions `W s` of the states, which can be undone, that turn the questions on the occasion `a` into those on the occasion `c s`. For the states in `D` the motions change without jumps in their rate. The states in `D` come near to all others, and a question does not lead out of `D`. The energy of a state that changes at the rate `v` is the mean value `⟪W s x, -i v⟫`, and for the states in `D` it stays above some limit all the way. Nothing here says when or where an occasion is. -/
def Later (E : R → Q → J →L[ℂ] J) (a b : R) : Prop :=
  ∃ (c : ℝ → R) (W : ℝ → J ≃ₗᵢ[ℂ] J) (D : Set J), c 0 = a ∧ c 1 = b ∧ (∀ x, W 0 x = x) ∧ (∀ s q x, W s (E a q x) = E (c s) q (W s x)) ∧
    Dense D ∧ (∀ q, ∀ x ∈ D, E a q x ∈ D) ∧ (∀ x ∈ D, ∀ s, DifferentiableAt ℝ (fun s => W s x) s) ∧ ∃ m : ℝ, ∀ x ∈ D, ∀ s v, HasDerivAt (fun s => W s x) v s → m * ‖x‖ ^ 2 ≤ (⟪W s x, -Complex.I • v⟫_ℂ).re

variable {M M' : Type*} [TopologicalSpace M] [PartialOrder M] [TopologicalSpace M'] [PartialOrder M'] {E : R → Q → J →L[ℂ] J} {P : R → Set M} {P' : R → Set M'}

/-- **An account of the bare questions by a spacetime `M`**, which may be curved. Every occasion is a moment of the spacetime, and one occasion is later than another one, by the energies of the questions, if and only if its moment is nowhere earlier. -/
structure Account (E : R → Q → J →L[ℂ] J) (P : R → Set M) : Prop where
  moments : Moments P
  order : ∀ a b, Later E a b ↔ P a ⊆ P b

theorem Account.compare (a : Account E P) (a' : Account E P') (r s : R) : P r ⊆ P s ↔ P' r ⊆ P' s := (a.order r s).symm.trans (a'.order r s)

/-- **Spacetime comes out of the bare questions, also if it is curved.** If two spacetimes with light both fit the same bare set of questions, then they are the same one. There is a one-to-one map between their events that takes near events to near ones, both ways, and that keeps which event can influence which. It takes the moment of every occasion in the one to the moment of this occasion in the other one. The energies at different places need not commute, space may be open or closed, and the smooth moments are enough. -/
theorem emerges [T2Space M] [T2Space M'] (a : Account E P) (a' : Account E P') (n : Nudges P) (n' : Nudges P') :
    ∃ θ : M ≃ₜ M', (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ r p, p ∈ P r ↔ θ p ∈ P' r :=
  same a.moments a'.moments n n' (a.compare a')

/-- **Two evenly expanding or static universes.** If both fit the same bare questions, there is a map from the events of the one to those of the other one that takes light to light. Space may be open or closed, and curved. The times may have a beginning and an end. -/
theorem universes {I I' : Set ℝ} {o o' : ℝ} {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y] (hI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (hI' : IsOpen I') (cI' : I'.OrdConnected) (ho' : o' ∈ I') {T : R → Even.Cut I o X} {T' : R → Even.Cut I' o' Y} (f : Even.Fine T) (f' : Even.Fine T')
    (h : ∀ a b, Later E a b ↔ ∀ x, (T a).1 x ≤ (T b).1 x) (h' : ∀ a b, Later E a b ↔ ∀ y, (T' a).1 y ≤ (T' b).1 y) :
    ∃ θ : Even.Event I X ≃ₜ Even.Event I' Y, (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ r p, p ∈ Even.upto (T r) ↔ θ p ∈ Even.upto (T' r) :=
  Even.cuts hI cI ho hI' cI' ho' f f' fun a b => (h a b).symm.trans (h' a b)

/-- A symmetry of the questions keeps which occasion is later. -/
theorem Later.moved {a b : R} (h : Later E a b) (U : J ≃ₗᵢ[ℂ] J) (π : R → R) (moves : ∀ r q x, U (E r q x) = E (π r) q (U x)) : Later E (π a) (π b) := by
  obtain ⟨c, W, D, ca, cb, none, mv, de, stay, di, m, hm⟩ := h
  have rate : ∀ {f : ℝ → J} {v : J} {s : ℝ}, HasDerivAt f v s → HasDerivAt (fun s => U (f s)) (U v) s := fun h => (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h
  have rate' : ∀ {f : ℝ → J} {v : J} {s : ℝ}, HasDerivAt (fun s => U (f s)) v s → HasDerivAt f (U.symm v) s := fun {f v s} h => by
    have := (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun s => (U.symm_apply_apply (f s)).symm)
  refine ⟨fun s => π (c s), fun s => (U.symm.trans (W s)).trans U, U '' D, congrArg π ca, congrArg π cb, fun x => ?_, fun s q x => ?_, U.surjective.denseRange.dense_image U.continuous de, ?_, ?_, m, ?_⟩
  · show U (W 0 (U.symm x)) = x
    rw [none, U.apply_symm_apply]
  · show U (W s (U.symm (E (π a) q x))) = E (π (c s)) q (U (W s (U.symm x)))
    have : U.symm (E (π a) q x) = E a q (U.symm x) := U.injective (by rw [U.apply_symm_apply, moves, U.apply_symm_apply])
    rw [this, mv, moves]
  · rintro q _ ⟨x, hx, rfl⟩
    exact ⟨E a q x, stay q x hx, moves a q x⟩
  · rintro _ ⟨x, hx, rfl⟩ s
    show DifferentiableAt ℝ (fun s => U (W s (U.symm (U x)))) s
    simp only [U.symm_apply_apply]
    exact (rate (di x hx s).hasDerivAt).differentiableAt
  · rintro _ ⟨x, hx, rfl⟩ s v hv
    have hv : HasDerivAt (fun s => U (W s (U.symm (U x)))) v s := hv
    simp only [U.symm_apply_apply] at hv
    have := hm x hx s (U.symm v) (rate' hv)
    rw [U.norm_map]
    refine this.trans (le_of_eq ?_)
    show _ = (⟪U (W s (U.symm (U x))), -Complex.I • v⟫_ℂ).re
    rw [U.symm_apply_apply, ← U.inner_map_map (W s x), map_smul, U.apply_symm_apply]

/-- **What leaves the set of the questions as it is.** A symmetry of the states that moves the occasions around by `π` is a motion of the spacetime that keeps nearness and influence. So the symmetries of spacetime, as far as the questions have them, need not be put in. -/
theorem symmetries [T2Space M] (a : Account E P) (n : Nudges P) (U : J ≃ₗᵢ[ℂ] J) (π : R ≃ R) (moves : ∀ r q x, U (E r q x) = E (π r) q (U x)) :
    ∃ θ : M ≃ₜ M, (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ r p, p ∈ P r ↔ θ p ∈ P (π r) := by
  refine same a.moments (a.moments.renamed π) n (n.renamed π) fun r s => ?_
  rw [← a.order, ← a.order]
  refine ⟨fun h => h.moved U π moves, fun h => ?_⟩
  have := h.moved U.symm π.symm fun r q x => U.injective (by rw [U.apply_symm_apply, moves, π.apply_symm_apply, U.apply_symm_apply])
  rwa [π.symm_apply_apply, π.symm_apply_apply] at this

/-- **Light, or places that are alone.** Let the bare questions fit a spacetime whose moments can go on near one event alone. If they also fit a spacetime in which two events that influence a third one always influence each other, as for separate places, then this is so in the first one too. With light and two places it is not so (`Even.light`). So the bare questions decide whether there is light. -/
theorem either [T2Space M'] (a : Account E P) (a' : Account E P') (n : Nudges P) (h : Independent.Rows M') : Independent.Rows M :=
  alone a.moments a'.moments n (a.compare a') h

section clocks
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
open Independent

omit [CompactSpace X] [CompactSpace Y] in
/-- A map between the events of separate places that keeps nearness and influence moves the places and relabels the times at each of them. -/
theorem relabel (θ : Spot X ≃ₜ Spot Y) (e : ∀ p q, p ≤ q ↔ θ p ≤ θ q) : ∃ (τ : X ≃ₜ Y) (g : X → ℝ → ℝ), (∀ x, StrictMono (g x)) ∧ ∀ t x, θ ((t, x) : ℝ × X) = ((g x t, τ x) : ℝ × Y) := by
  have back : ∀ x y, x ≤ y ↔ θ.symm x ≤ θ.symm y := fun x y => by rw [e, θ.apply_symm_apply, θ.apply_symm_apply]
  have same : ∀ (x : X) (t s : ℝ), (θ ((t, x) : ℝ × X)).2 = (θ ((s, x) : ℝ × X)).2 := fun x t s => by
    rcases le_total t s with h | h
    · exact ((e _ _).mp (⟨rfl, h⟩ : @LE.le (Spot X) _ (t, x) (s, x))).1
    · exact ((e _ _).mp (⟨rfl, h⟩ : @LE.le (Spot X) _ (s, x) (t, x))).1.symm
  have same' : ∀ (y : Y) (t s : ℝ), (θ.symm ((t, y) : ℝ × Y)).2 = (θ.symm ((s, y) : ℝ × Y)).2 := fun x t s => by
    rcases le_total t s with h | h
    · exact ((back _ _).mp (⟨rfl, h⟩ : @LE.le (Spot Y) _ (t, x) (s, x))).1
    · exact ((back _ _).mp (⟨rfl, h⟩ : @LE.le (Spot Y) _ (s, x) (t, x))).1.symm
  let τ : X ≃ₜ Y := {
    toFun := fun x => (θ ((0, x) : ℝ × X)).2
    invFun := fun y => (θ.symm ((0, y) : ℝ × Y)).2
    left_inv := fun x => by
      show (θ.symm ((0, (θ ((0, x) : ℝ × X)).2) : ℝ × Y)).2 = x
      rw [same' _ 0 (θ ((0, x) : ℝ × X)).1]
      exact congrArg Prod.snd (θ.symm_apply_apply ((0, x) : ℝ × X))
    right_inv := fun y => by
      show (θ ((0, (θ.symm ((0, y) : ℝ × Y)).2) : ℝ × X)).2 = y
      rw [same _ 0 (θ.symm ((0, y) : ℝ × Y)).1]
      exact congrArg Prod.snd (θ.apply_symm_apply ((0, y) : ℝ × Y))
    continuous_toFun := continuous_snd.comp (θ.continuous.comp (Continuous.prodMk_right (0 : ℝ)))
    continuous_invFun := continuous_snd.comp (θ.symm.continuous.comp (Continuous.prodMk_right (0 : ℝ))) }
  refine ⟨τ, fun x t => (θ ((t, x) : ℝ × X)).1, fun x t s h => ?_, fun t x => Prod.ext rfl (same x t 0)⟩
  have l : @LT.lt (Spot X) _ (t, x) (s, x) := lt_iff.mpr ⟨rfl, h⟩
  have : θ ((t, x) : ℝ × X) < θ ((s, x) : ℝ × X) := lt_of_le_of_ne ((e _ _).mp l.le) fun k => l.ne (θ.injective k)
  exact (lt_iff.mp this).2

/-- **Places and the time at each of them, also if their energies do not commute.** Let two accounts of the same bare questions both say that there are places whose clocks go on by themselves, and that there is one occasion for every setting of the clocks. Then the places are the same, near ones near each other, and the clocks at the two places that belong together show the same times, up to other names `g x` for the times, in the same order. The energy at a place may depend on what the clocks at the other places show. -/
theorem clocks {T : R → C(X, ℝ)} {T' : R → C(Y, ℝ)} (all : Function.Bijective T) (all' : Function.Bijective T') (o : ∀ a b, Later E a b ↔ ∀ x, T a x ≤ T b x) (o' : ∀ a b, Later E a b ↔ ∀ y, T' a y ≤ T' b y) :
    ∃ (τ : X ≃ₜ Y) (g : X → ℝ → ℝ), (∀ x, StrictMono (g x)) ∧ ∀ r x, T' r (τ x) = g x (T r x) := by
  obtain ⟨θ, e, mem⟩ := same_sharp (P := fun r => upto (T r)) (Q := fun r => upto (T' r))
    ((Independent.moments (X := X)).renamed (Equiv.ofBijective T all)) ((Independent.moments (X := Y)).renamed (Equiv.ofBijective T' all'))
    ((sharp (X := X)).renamed (Equiv.ofBijective T all)) ((sharp (X := Y)).renamed (Equiv.ofBijective T' all'))
    fun a b => (nowhere _ _).trans ((o a b).symm.trans ((o' a b).trans (nowhere _ _).symm))
  obtain ⟨τ, g, mono, h⟩ := relabel θ e
  refine ⟨τ, g, mono, fun r x => ?_⟩
  have key : ∀ t, t ≤ T r x ↔ g x t ≤ T' r (τ x) := fun t => by
    have := mem r ((t, x) : ℝ × X)
    rw [h] at this
    exact this
  refine le_antisymm ?_ ((key _).mp le_rfl)
  obtain ⟨⟨t, x'⟩, ht⟩ := θ.surjective ((T' r (τ x), τ x) : ℝ × Y)
  have ht : ((g x' t, τ x') : ℝ × Y) = (T' r (τ x), τ x) := (h t x').symm.trans ht
  have ex : x' = x := τ.injective (congrArg Prod.snd ht)
  have et : g x' t = T' r (τ x) := congrArg Prod.fst ht
  rw [ex] at et
  rw [← et]
  exact (mono x).monotone ((key t).mpr et.le)

end clocks

#print axioms emerges
#print axioms universes
#print axioms symmetries
#print axioms either
#print axioms relabel
#print axioms clocks
end Upward
