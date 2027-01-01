import Anypart
import Anywidths

/- **Histories for any metric on the space of the heavy variables.**

Hamilton's function of the heavy variables (`ham`) has a metric that depends on them, a shift and a potential. A history (`Motion`) moves by Hamilton's equations. For the variables of relativity, with any lapse and any shift, these are Einstein's equations. The equations for a packet that goes along a history are in `Goes`. That there is always a solution is proved in `Anygoes` (`goes_exist`).

**What is proved.** Along a history the phase of the packet takes away the value, the slope and the bend of Hamilton's function (`turns_is`). -/
namespace Anyhistory
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Hamilton's function** of the heavy variables at the place `q` with the momentum `p`. In relativity it is zero in every universe. -/
noncomputable def ham (L : Law ι W) (p q : ι → ℝ) : ℝ := ∑ i, ∑ j, L.metric q i j * p i * p j + 2 * ∑ i, L.shift q i * p i + L.V q
/-- The speed of the heavy variables at the place `q` with the momentum `p`. -/
noncomputable def speed (L : Law ι W) (p q : ι → ℝ) (i : ι) : ℝ := ∑ j, L.metric q i j * p j + L.shift q i

/-- Hamilton's function with a complex step away from a real momentum. -/
theorem symbol_step (L : Law ι W) (even : ∀ q i j, L.metric q i j = L.metric q j i) (p q : ι → ℝ) (y : ι → ℂ) :
    symbol L q (fun i => p i + y i) = ham L p q + 2 * ∑ i, (speed L p q i : ℂ) * y i + ∑ i, ∑ j, (L.metric q i j : ℂ) * y i * y j := by
  have a : ∑ i, ∑ j, (L.metric q i j : ℂ) * (p i + y i) * (p j + y j) = ∑ i, ∑ j, (L.metric q i j : ℂ) * p i * p j + 2 * ∑ i, (∑ j, (L.metric q i j : ℂ) * p j) * y i + ∑ i, ∑ j, (L.metric q i j : ℂ) * y i * y j := by
    have s : ∑ i, ∑ j, (L.metric q i j : ℂ) * p i * y j = ∑ i, (∑ j, (L.metric q i j : ℂ) * p j) * y i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [even q j i]
    have s' : ∑ i, ∑ j, (L.metric q i j : ℂ) * y i * p j = ∑ i, (∑ j, (L.metric q i j : ℂ) * p j) * y i :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [two_mul]
    nth_rewrite 1 [← s]
    rw [← s']
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [symbol, a, ham]
  have b : ∑ i, (L.shift q i : ℂ) * (p i + y i) = ∑ i, (L.shift q i : ℂ) * p i + ∑ i, (L.shift q i : ℂ) * y i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have d : ∑ i, (speed L p q i : ℂ) * y i = ∑ i, (∑ j, (L.metric q i j : ℂ) * p j) * y i + ∑ i, (L.shift q i : ℂ) * y i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [speed]; push_cast; ring
  rw [b, d]
  push_cast
  ring

theorem ham_smooth {L : Law ι W} {n : ℕ} (o : L.Smooth n) (p : ι → ℝ) : ContDiff ℝ (n + 3 : ℕ) (ham L p) := by
  have h₁ := o.metric
  have h₂ := o.shift
  have h₃ := o.V
  unfold ham
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => ((h₁ i j).mul contDiff_const).mul contDiff_const).add (contDiff_const.mul (ContDiff.sum fun i _ => (h₂ i).mul contDiff_const))).add h₃

theorem speed_smooth {L : Law ι W} {n : ℕ} (o : L.Smooth n) (p : ι → ℝ) (i : ι) : ContDiff ℝ (n + 3 : ℕ) fun q => speed L p q i := by
  unfold speed
  exact (ContDiff.sum fun j _ => (o.metric i j).mul contDiff_const).add (o.shift i)

section
variable [DecidableEq ι]

/-- **A history of the heavy variables** for any metric, shift and potential: Hamilton's equations for half of Hamilton's function. -/
structure Motion (L : Law ι W) (T : ℝ) (q₀ p : ℝ → ι → ℝ) : Prop where
  goes : ∀ s ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => q₀ s i) (speed L (p s) (q₀ s) i) s
  pushed : ∀ s ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => p s i) (-(1 / 2) * hill (ham L (p s)) (q₀ s) i) s

/-- How the speed in the direction `i` changes with the place in the direction `k`. -/
noncomputable def shear (L : Law ι W) (p q : ι → ℝ) (i k : ι) : ℝ := hill (fun q => speed L p q i) q k

/-- The slope of the width of a packet that goes along a history. -/
noncomputable def widens (L : Law ι W) (p q : ι → ℝ) (N : ι → ι → ℂ) (i j : ι) : ℂ :=
  -(bowl (ham L p) q i j : ℂ) - ∑ k, (shear L p q k i : ℂ) * N k j - ∑ k, N i k * (shear L p q k j : ℂ) - ∑ k, ∑ l, N i k * (L.metric q k l : ℂ) * N l j

/-- The equations for the width `M`, the number `c` and the phase `A` of a packet that goes along a history. -/
structure Goes (L : Law ι W) (T : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) : Prop where
  even : ∀ s i j, M s i j = M s j i
  width : ∀ s ∈ Icc 0 T, ∀ i j, HasDerivAt (fun s => M s i j) (widens L (p s) (q₀ s) (M s) i j) s
  number : ∀ s ∈ Icc 0 T, HasDerivAt c (-(1 / 2) * (starRingEnd ℂ) (trace L (q₀ s) (fun i => (p s i : ℂ)) fun i j => (starRingEnd ℂ) (M s i j)) * c s) s
  phase : ∀ s ∈ Icc 0 T, HasDerivAt A (∑ i, p s i * speed L (p s) (q₀ s) i - 1 / 2 * ham L (p s) (q₀ s)) s
  held : Held T M

theorem Motion.cont {L : Law ι W} {T : ℝ} {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) : ContinuousOn q₀ (Icc 0 T) :=
  continuousOn_pi.mpr fun i s hs => (y.goes s hs i).continuousAt.continuousWithinAt

theorem Motion.cont_p {L : Law ι W} {T : ℝ} {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) : ContinuousOn p (Icc 0 T) :=
  continuousOn_pi.mpr fun i s hs => (y.pushed s hs i).continuousAt.continuousWithinAt

/-- The value, the slope and the bend of Hamilton's function at a history, at the distance `x`. -/
noncomputable def three (L : Law ι W) (p q : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) : ℂ :=
  ham L p q + (∑ i, (hill (ham L p) q i : ℂ) * x i + 2 * ∑ i, (speed L p q i : ℂ) * bend N x i)
    + (∑ i, (x i : ℂ) * ∑ j, (bowl (ham L p) q i j : ℂ) * x j + 2 * ∑ i, (∑ k, (shear L p q i k : ℂ) * x k) * bend N x i + ∑ i, ∑ j, (L.metric q i j : ℂ) * bend N x i * bend N x j)

/-- **The phase takes away the value, the slope and the bend of Hamilton's function**, if the middle moves by Hamilton's equations and the width by the equation that belongs to them. -/
theorem turns_is (L : Law ι W) (p q : ι → ℝ) {N : ι → ι → ℂ} (even : ∀ i j, N i j = N j i) (x : ι → ℝ) :
    turns (∑ i, p i * speed L p q i - 1 / 2 * ham L p q) p (fun i => -(1 / 2) * hill (ham L p) q i) (speed L p q) N (widens L p q N) x = -(1 / 2) * three L p q N x := by
  obtain ⟨b, hb⟩ : ∃ b : ι → ℂ, b = bend N x := ⟨_, rfl⟩
  have side' : ∀ u : ι → ℂ, ∑ i, (x i : ℂ) * ∑ k, N i k * u k = ∑ k, b k * u k := fun u => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hb, bend, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [even k i]; ring
  have one : ∀ i, bend (widens L p q N) x i = -(∑ j, (bowl (ham L p) q i j : ℂ) * x j) - ∑ k, (shear L p q k i : ℂ) * b k - ∑ k, N i k * (∑ j, (shear L p q k j : ℂ) * x j) - ∑ k, N i k * (∑ l, (L.metric q k l : ℂ) * b l) := fun i => by
    have e1 : ∑ j, (∑ k, (shear L p q k i : ℂ) * N k j) * x j = ∑ k, (shear L p q k i : ℂ) * b k := by
      simp only [Finset.sum_mul, hb, bend, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, (∑ k, N i k * (shear L p q k j : ℂ)) * x j = ∑ k, N i k * (∑ j, (shear L p q k j : ℂ) * x j) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have e3 : ∑ j, (∑ k, ∑ l, N i k * (L.metric q k l : ℂ) * N l j) * x j = ∑ k, N i k * (∑ l, (L.metric q k l : ℂ) * b l) := by
      simp only [Finset.sum_mul, hb, bend, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← e1, ← e2, ← e3, bend, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [widens]; ring
  have inner : ∑ i, (x i : ℂ) * bend (widens L p q N) x i = -(∑ i, (x i : ℂ) * ∑ j, (bowl (ham L p) q i j : ℂ) * x j) - 2 * ∑ i, (∑ k, (shear L p q i k : ℂ) * x k) * b i - ∑ i, ∑ j, (L.metric q i j : ℂ) * b i * b j := by
    have e4 : ∑ i, (x i : ℂ) * ∑ k, (shear L p q k i : ℂ) * b k = ∑ i, (∑ k, (shear L p q i k : ℂ) * x k) * b i := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    have e5 := side' fun k => ∑ j, (shear L p q k j : ℂ) * x j
    have e6 := side' fun k => ∑ l, (L.metric q k l : ℂ) * b l
    have e7 : ∑ k, b k * ∑ l, (L.metric q k l : ℂ) * b l = ∑ i, ∑ j, (L.metric q i j : ℂ) * b i * b j := Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e8 : ∑ k, b k * ∑ j, (shear L p q k j : ℂ) * x j = ∑ i, (∑ k, (shear L p q i k : ℂ) * x k) * b i := Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp only [one, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [e4, e5, e6, e7, e8]
    ring
  have a : ∑ i, (((-(1 / 2) * hill (ham L p) q i : ℝ) : ℂ) * x i - p i * (speed L p q i : ℂ)) = -(1 / 2) * ∑ i, (hill (ham L p) q i : ℂ) * x i - ∑ i, (p i : ℂ) * (speed L p q i : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [turns, inner, a, three, ← hb]
  push_cast
  ring
end

#print axioms symbol_step
#print axioms ham_smooth
#print axioms speed_smooth
#print axioms Motion.cont
#print axioms Motion.cont_p
#print axioms turns_is
end Anyhistory
