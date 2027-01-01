import OscillatorApproxClosure

/-! # A single family of finite sections approximating a completed state -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


instance : NeBot refinement := by
  unfold refinement
  infer_instance

variable {m c : ℝ} {Ψ : R → Space} {F : R → P} {σ r : R} {ε δ : ℝ}

theorem Fit.mono (h : Fit m c Ψ F σ r ε) (b : ε ≤ δ) : Fit m c Ψ F σ r δ :=
  ⟨h.value.trans_le b,h.equation.trans_le b⟩

/-- Parameterize the convergence both for a sequence in a chosen span
and for one directed family valid simultaneously in every finite span. -/
def Converges {ι : Type} (l : Filter ι) (A : ι → R → P) (m c : ℝ)
    (Ψ : R → Space) (W : Submodule ℝ R) : Prop :=
  ∀ (K : Band) (M ε : ℝ), 0 < ε → ∀ᶠ i in l, ∀ x : Sample K M,
    x.σ ∈ W → x.r ∈ W → Fit m c Ψ (A i) x.σ x.r ε

namespace Hilbert

private def target (n : ℕ) := 1 / ((n:ℝ)+1)
private def range (n : ℕ) : Band where
  lo := target n
  hi := n+1
  positive := by unfold target; positivity
  ordered := by
    have h : 1 ≤ (n:ℝ)+1 := by simp
    exact (one_div_le_one_div_of_le one_pos h).trans (by simp)

private theorem directed (K : Band) (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, target n ≤ ε ∧ (range n).lo ≤ K.lo ∧ K.hi ≤ (range n).hi ∧ M ≤ (n:ℝ)+1 := by
  have a : Tendsto target atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have b : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact (a.eventually (ge_mem_nhds he)).and ((a.eventually (ge_mem_nhds K.positive)).and
    ((b.eventually (eventually_ge_atTop K.hi)).and (b.eventually (eventually_ge_atTop M))))

private abbrev span (s : Finset R) := Submodule.span ℝ (s : Set R)
private instance span_fin (s : Finset R) : FiniteDimensional ℝ (span s) :=
  (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Finset.finite_toSet s))

variable (u : Solution m c Ψ)

private theorem exists_fit (u : Solution m c Ψ) (s : Finset R) (n : ℕ) :
    ∃ F, Section F ∧ ∀ x : Sample (range n) (n+1), x.σ ∈ span s → x.r ∈ span s →
      Fit m c Ψ F x.σ x.r (target n) :=
  in_closure u (span s) (range n) (n+1) (target n) (by unfold target; positivity)

def family (i : Index) : R → P := (exists_fit u i.1 i.2).choose

theorem section_mem (i : Index) : Section (family u i) :=
  (exists_fit u i.1 i.2).choose_spec.1

private theorem eventually_fit (u : Solution m c Ψ) (K : Band) (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Finset R, ∀ x : Sample K M, x.σ ∈ span s → x.r ∈ span s →
      Fit m c Ψ (family u (s,n)) x.σ x.r ε := by
  filter_upwards [directed K M ε he] with n hn s x hσ hr
  let y : Sample (range n) (n+1) :=
    ⟨x.σ,x.r,fun y => ⟨hn.2.1.trans (x.band y).1,(x.band y).2.trans hn.2.2.1⟩,
      fun y => (x.cap y).trans hn.2.2.2⟩
  exact ((exists_fit u s n).choose_spec.2 y hσ hr).mono hn.1

/-- One net, independent of the patch and of the directions. -/
theorem net (W : Submodule ℝ R) [FiniteDimensional ℝ W] :
    Converges refinement (family u) m c Ψ W := by
  intro K M ε he
  obtain ⟨s,hs⟩ := (Submodule.fg_iff_finiteDimensional W).mpr inferInstance
  filter_upwards [(eventually_ge_atTop s).prod_mk (eventually_fit u K M ε he)] with i hi x hσ hr
  have a : W ≤ span i.1 := hs ▸ Submodule.span_mono (Finset.coe_subset.mpr hi.1)
  exact hi.2 _ x (a hσ) (a hr)

include u
/-- Fixing a finite span yields a sequence for every band and bound. -/
theorem seq (W : Submodule ℝ R) [FiniteDimensional ℝ W] :
    ∃ A : ℕ → R → P, (∀ n, Section (A n)) ∧ Converges atTop A m c Ψ W := by
  obtain ⟨s,hs⟩ := (Submodule.fg_iff_finiteDimensional W).mpr inferInstance
  refine ⟨fun n => family u (s,n),fun _ => section_mem _ _,?_⟩
  intro K M ε he
  filter_upwards [eventually_fit u K M ε he] with n hn x hσ hr
  have a : W ≤ span s := hs.ge
  exact hn s x (a hσ) (a hr)

#print axioms section_mem
#print axioms net
#print axioms seq
end Hilbert
end ADM.Quantum.HalfFock.Oscillator.Approx
