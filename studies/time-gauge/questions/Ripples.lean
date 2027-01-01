import Even
import Advance

/- A free quantum field, with a mass or without one, in a space `Y` with any number of dimensions, flat or curved. Time runs over a stretch `I`, which may have a beginning and an end. A moment is a smooth function `T` on the space that is less steep than light. The questions on a moment ask for the field and for its change across the moment, with smooth weights on the places. From the classical waves of the field only textbook facts are used (`Waves`). By `Advance` the occasions follow each other, by the energy that the questions add, only if no place goes back in time (`ahead`). With the vacuum of the field the other direction holds as well, and then the bare questions have this spacetime as their only account (`only`). -/
namespace Ripples
open Set Filter Topology MeasureTheory Layers Drawn
export Advance (Smooth Test weight integrable alike)

variable {Y : Type*} [MetricSpace Y]

/-- A smooth moment. -/
def Moment (I : Set ℝ) (o : ℝ) (𝒮 : Set (Y → ℝ)) := {T : Even.Cut I o Y // T.1 ∈ 𝒮}

variable {I : Set ℝ} {o : ℝ} {𝒮 : Set (Y → ℝ)} [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} {K Q : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup Q] [Module ℝ Q]

/-- **The classical waves of a free field**, for the questions on all smooth moments. See `Advance.Waves`. -/
abbrev Waves (I : Set ℝ) (m : Measure Y) (see see' see'' : K → ℝ × Y → ℝ) (σ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ) (ask : Moment I o 𝒮 → Q ≃ₗ[ℝ] K) (push : Test 𝒮 → Q) (lapse : Moment I o 𝒮 → Y → ℝ) : Prop :=
  Advance.Waves I m (fun T : Moment I o 𝒮 => T.1.1) see see' see'' σ ask push lapse

variable {see see' see'' : K → ℝ × Y → ℝ} {σ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {ask : Moment I o 𝒮 → Q ≃ₗ[ℝ] K} {push : Test 𝒮 → Q} {lapse : Moment I o 𝒮 → Y → ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The smooth moments are not steeper than light. -/
theorem family : Advance.Family I (fun T : Moment I o 𝒮 => T.1.1) 1 where
  inn := fun T x => T.1.2.1 x
  one := le_rfl
  lip := fun T x y => by
    obtain ⟨-, ⟨k, k0, k1, sl⟩, -⟩ := T.1.2
    have h₁ := sl x y
    have h₂ := sl y x
    rw [dist_comm] at h₂
    have : k * dist x y ≤ dist x y := mul_le_of_le_one_left dist_nonneg k1.le
    rw [one_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem cont (T : Moment I o 𝒮) : Continuous T.1.1 := T.1.cont

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem inn (T : Moment I o 𝒮) (x : Y) : T.1.1 x ∈ I := T.1.2.1 x

omit [BorelSpace Y] in
/-- No two times at a place have the same values of all waves. -/
theorem apart (l : Waves I m see see' see'' σ ask push lapse) (x : Y) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (h : ∀ k, see k (t, x) = see k (s, x)) : t = s := Advance.apart l x ht hs h

variable [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {W : K → J ≃ₗᵢ[ℂ] J} {μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {Ω : J}

/-- The questions about the field on the moment `T`, as operators. -/
noncomputable def field (W : K → J ≃ₗᵢ[ℂ] J) (ask : Moment I o 𝒮 → Q ≃ₗ[ℝ] K) (T : Moment I o 𝒮) (q : Q) : J →L[ℂ] J := (W (ask T q)).toContinuousLinearEquiv.toContinuousLinearMap

/-- **For a free field the energies say what is later, in any number of dimensions.** If on some way from the moment `S` to the moment `T` no question draws energy without limit, then `T` is at no place earlier than `S`. -/
theorem ahead [Nontrivial J] (S : Smooth 𝒮) (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (w : Kicks.Weyl W σ) {T U : Moment I o 𝒮} (h : After (field W ask) T U) (x : Y) : T.1.1 x ≤ U.1.1 x :=
  Advance.ahead S l family oI cI w h x

variable [ProperSpace Y] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **This spacetime with its smooth moments is an account of the bare questions about the field.** The two facts that are used of the vacuum are known. `Rest`: the answers have a normal distribution, and the waves lead from the vacuum to near every state. `way`: from every moment there is a way to every later one, on which the rates of the waves come from the energy that they carry through the moments. -/
theorem account [Nontrivial J] (S : Smooth 𝒮) (fine : Even.Fine fun T : Moment I o 𝒮 => T.1) (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment I o 𝒮, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o 𝒮, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s) :
    Account (field W ask) fun T : Moment I o 𝒮 => Even.upto T.1 :=
  ⟨Even.moments oI cI ho fine, fun T U => ⟨fun h => Even.nowhere.mpr (ahead S l oI cI w h), fun h => by
    obtain ⟨c, ca, cb, hc⟩ := way T U (Even.nowhere.mp h)
    exact Vacuum.allows (ι := ask) w e ca cb fun s => by
      obtain ⟨v, v', h⟩ := hc s
      exact ⟨_, Vacuum.flows h⟩⟩⟩

/-- **The bare questions about a free quantum field have the spacetime of the field as their only account.** Take away from every question the time and the place where it is asked. Let some spacetime `M` have moments such that one occasion is later than another one, by the energies that the questions add, if and only if its moment in `M` is nowhere earlier. Then `M` is the spacetime of the field: there is a one-to-one map that keeps nearness, that keeps which event can influence which, and that takes the moment `T` to the moment of the same occasion in `M`. Space may have any number of dimensions and any curvature, and time may have a beginning and an end. -/
theorem only [Nontrivial J] (S : Smooth 𝒮) (fine : Even.Fine fun T : Moment I o 𝒮 => T.1) (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment I o 𝒮, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o 𝒮, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    {M : Type*} [TopologicalSpace M] [PartialOrder M] [T2Space M] {P : Moment I o 𝒮 → Set M} (a : Account (field W ask) P) (n : Nudges P) :
    ∃ θ : Even.Event I Y ≃ₜ M, (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ T p, p ∈ Even.upto T.1 ↔ θ p ∈ P T :=
  emerges (account S fine l oI cI ho w e way) a (Even.nudges cI fine) n

#print axioms ahead
#print axioms account
#print axioms only
end Ripples
