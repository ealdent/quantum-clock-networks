import OscillatorApproxGraph

/-! # One directed family for every finite-dimensional test patch -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


abbrev Index := Finset R × ℕ
def refinement : Filter Index := (atTop : Filter (Finset R)) ×ˢ (atTop : Filter ℕ)

private def width (n : ℕ) : ℝ := (n:ℝ) + 1
private def tolerance (n : ℕ) : ℝ := 1 / width n
private theorem tol_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance width; positivity

private def window (n : ℕ) : Band where
  lo := tolerance n
  hi := width n
  positive := tol_pos n
  ordered := by
    have h : 1 ≤ width n := by unfold width; simp
    exact (one_div_le_one_div_of_le one_pos h).trans (by simpa using h)

private theorem refine_window (K : Band) (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, tolerance n ≤ ε ∧ tolerance n ≤ K.lo ∧ K.hi ≤ width n ∧ M ≤ width n := by
  have a : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have b : Tendsto width atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact (a.eventually (ge_mem_nhds hε)).and ((a.eventually (ge_mem_nhds K.positive)).and
    ((b.eventually (eventually_ge_atTop K.hi)).and (b.eventually (eventually_ge_atTop M))))

variable (m : ℝ) {c : ℝ} (hc : c ≠ 0) (σ₀ : R) (p : P)

/-- The projection index and approximation index are independent. In
particular enlarging the collection of directions cannot spoil accuracy
on the old finite-dimensional patch. -/
def approximant (i : Index) (σ : R) : P :=
  (estimate (window i.2) (width i.2) m hc σ₀ p (tolerance i.2) (tol_pos i.2)).choose
    ((Projection.onto i.1).map σ)

theorem admissible (i : Index) : Section (approximant m hc σ₀ p i) :=
  (estimate (window i.2) (width i.2) m hc σ₀ p (tolerance i.2) (tol_pos i.2)).choose_spec.1
    (Projection.onto i.1)

private theorem eventually_on (K : Band) (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (s : Finset R) (x : Sample K M),
      (Projection.onto s).map x.σ = x.σ → (Projection.onto s).map x.r = x.r →
      Error m c σ₀ p (approximant m hc σ₀ p (s,n)) x.σ x.r ε := by
  filter_upwards [refine_window K M ε hε] with n hn s x hσ hr
  let y : Sample (window n) (width n) :=
    ⟨x.σ,x.r,fun u => ⟨hn.2.1.trans (x.band u).1,(x.band u).2.trans hn.2.2.1⟩,
      fun u => (x.cap u).trans hn.2.2.2⟩
  exact ((estimate (window n) (width n) m hc σ₀ p (tolerance n) (tol_pos n)).choose_spec.2
    (Projection.onto s) y hσ hr).mono hn.1

/-- All four errors tend uniformly to zero on the entire band in W, for
every uniformly bounded set of directions in W. The same net works for
every W, with no dependence on the band, directions, or a desired error. -/
theorem graph (W : Submodule ℝ R) [FiniteDimensional ℝ W]
    (K : Band) (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in refinement, ∀ x : Sample K M, x.σ ∈ W → x.r ∈ W →
      Error m c σ₀ p (approximant m hc σ₀ p i) x.σ x.r ε := by
  filter_upwards [(Projection.eventually_fixes W).prod_mk
    (eventually_on m hc σ₀ p K M ε hε)] with i hi x hσ hr
  exact hi.2 i.1 x (hi.1 _ hσ) (hi.1 _ hr)

include hc
/-- A single ordinary sequence suffices if the ambient span is fixed. -/
theorem sequence (W : Submodule ℝ R) [FiniteDimensional ℝ W] :
    ∃ A : ℕ → R → P, (∀ n, Section (A n)) ∧
      ∀ (K : Band) (M ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x : Sample K M,
        x.σ ∈ W → x.r ∈ W → Error m c σ₀ p (A n) x.σ x.r ε := by
  obtain ⟨s,hs⟩ := (Projection.eventually_fixes W).exists
  refine ⟨fun n => approximant m hc σ₀ p (s,n),fun n => admissible _ _ _ _ (s,n),?_⟩
  intro K M ε hε
  filter_upwards [eventually_on m hc σ₀ p K M ε hε] with n hn x hσ hr
  exact hn s x (hs _ hσ) (hs _ hr)

#print axioms admissible
#print axioms graph
#print axioms sequence
end ADM.Quantum.HalfFock.Oscillator.Approx
