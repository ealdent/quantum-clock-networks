import SliceFrame

/-! # Commuting metric readings and their time derivatives on one slice -/
noncomputable section
namespace ADM.Slice

open Filter Set
open scoped Topology

variable {A : Type*} [NormedRing A] {ι : Type*}
variable {R : ι → ℝ → X → A} {t : ℝ}

/-- The admissible time neighborhood may depend on both locations and components.
There is no commutation assumption at coincident locations. -/
def NearReads (R : ι → ℝ → X → A) (t : ℝ) : Prop :=
  ∀ i j x y, x ≠ y → ∀ᶠ s in 𝓝 t, Commute (R i t x) (R j s y)

/-- On a periodic lift, even distinct coordinates may refer to one geometric point. -/
def DenseReads (R : ι → ℝ → X → A) (t : ℝ) : Prop :=
  ∀ i j y, Dense {x | ∀ᶠ s in 𝓝 t, Commute (R i t x) (R j s y)}

theorem DenseReads.of_separated {P : X → X → Prop} (hp : ∀ y, Dense {x | P x y})
    (h : ∀ i j x y, P x y → ∀ᶠ s in 𝓝 t, Commute (R i t x) (R j s y)) :
    DenseReads R t :=
  fun i j y => (hp y).mono fun x hx => h i j x y hx

theorem NearReads.dense (h : NearReads R t) : DenseReads R t :=
  DenseReads.of_separated (P := fun x y => x ≠ y) (fun y => dense_compl_singleton y) h

theorem commute_dense {F : X → A} {b : A} {S : Set X}
    (hS : Dense S) (hc : Continuous F) (h : ∀ x ∈ S, Commute (F x) b)
    (x : X) : Commute (F x) b :=
  closure_minimal (t := {z | F z * b = b * F z}) (fun z hz => (h z hz).eq)
    (isClosed_eq (hc.mul continuous_const) (continuous_const.mul hc)) (hS x)

/-- Simultaneous norm limits, including nets of pairs of spatial averages. -/
theorem commute_limit {α : Type*} {l : Filter α} [l.NeBot] {F G : α → A} {a b : A}
    (hF : Tendsto F l (𝓝 a)) (hG : Tendsto G l (𝓝 b))
    (h : ∀ᶠ s in l, Commute (F s) (G s)) : Commute a b :=
  tendsto_nhds_unique_of_eventuallyEq (hF.mul hG) (hG.mul hF) (h.mono fun _ hs => hs.eq)

/-- Only the first factor needs to be continuous in the spatial variable. -/
theorem commute_diagonal {F : X → A} {b : A} {y : X}
    (hc : ContinuousAt F y) (h : ∀ x, x ≠ y → Commute (F x) b) : Commute (F y) b := by
  apply commute_limit (l := 𝓝[≠] y) hc.continuousWithinAt tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact h x hx

theorem DenseReads.value (h : DenseReads R t) (hc : ∀ i, Continuous (R i t))
    (i j : ι) (x y : X) : Commute (R i t x) (R j t y) :=
  commute_dense (h i j y) (hc i) (fun z hz =>
    (show ∀ᶠ s in 𝓝 t, Commute (R i t z) (R j s y) from hz).self_of_nhds) x

theorem NearReads.value (h : NearReads R t) (hc : ∀ i, Continuous (R i t))
    (i j : ι) (x y : X) : Commute (R i t x) (R j t y) :=
  h.dense.value hc i j x y

variable [NormedAlgebra ℝ A]

/-- Differentiate a genuine neighborhood identity in a possibly noncommutative algebra. -/
theorem commute_derivative {F : ℝ → A} {a b : A}
    (hd : HasDerivAt F b t) (h : ∀ᶠ s in 𝓝 t, Commute a (F s)) : Commute a b := by
  exact (hd.const_mul a).unique ((hd.mul_const a).congr_of_eventuallyEq
    (h.mono fun _ hs => hs.eq))

/-- First differentiate with locations separated, then move the undifferentiated
reading toward the second location. No spatial regularity of D is needed. -/
theorem DenseReads.velocity {D : ι → X → A} (h : DenseReads R t)
    (hc : ∀ i, Continuous (R i t))
    (hd : ∀ i x, HasDerivAt (fun s => R i s x) (D i x) t)
    (i j : ι) (x y : X) : Commute (R i t x) (D j y) :=
  commute_dense (h i j y) (hc i) (fun _ hz => commute_derivative (hd j y) hz) x

theorem NearReads.velocity {D : ι → X → A} (h : NearReads R t)
    (hc : ∀ i, Continuous (R i t))
    (hd : ∀ i x, HasDerivAt (fun s => R i s x) (D i x) t)
    (i j : ι) (x y : X) : Commute (R i t x) (D j y) :=
  h.dense.velocity hc hd i j x y

/-- Independent neighborhoods in the two time arguments also give commutation
of two velocities. This stronger hypothesis is unnecessary for a mean and its rate. -/
theorem commute_velocities {D : ι → X → A}
    (h : ∀ i j x y, x ≠ y → ∀ᶠ s in 𝓝 t, ∀ᶠ r in 𝓝 t,
      Commute (R i s x) (R j r y))
    (hc : ∀ i, Continuous (D i))
    (hd : ∀ i x, HasDerivAt (fun s => R i s x) (D i x) t)
    (i j : ι) (x y : X) : Commute (D i x) (D j y) := by
  have off (z : X) (hz : z ≠ y) : Commute (D i z) (D j y) := by
    apply Commute.symm
    apply commute_derivative (hd i z)
    exact (h i j z y hz).mono fun _ hs => (commute_derivative (hd j y) hs).symm
  by_cases hxy : x = y
  · subst x
    exact commute_diagonal (hc i).continuousAt off
  · exact off x hxy

#print axioms commute_velocities
#print axioms commute_limit
#print axioms DenseReads.velocity
#print axioms NearReads.value
#print axioms NearReads.velocity

end ADM.Slice
