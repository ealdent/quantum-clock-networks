import SplitWick
import SplitWickLimitCube
import SplitWickLimitTrace
import SplitWickLimitVacuum

/-! # A common real Fourier domain and a conditional commutator limit -/
noncomputable section
namespace ADM.SplitWick.Wave.Cube
open Grid Filter Topology
set_option maxHeartbeats 800000

/-- The odd side lengths 21, 23, 25, ... . -/
abbrev side (j : ℕ) : ℕ := 2*(j+10)+1

theorem side_tendsto : Tendsto side atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with j hj
  unfold side
  omega

theorem odd_cube (j : ℕ) (k : Frequency) :
    k ∈ (frame (side j)).modes ↔ ∀ i, (k i).natAbs ≤ j+10 := by
  change k ∈ modes (side j) ↔ _
  rw [mem_modes]
  apply forall_congr'
  intro i
  unfold side
  omega

/-- Transfer a finite operator commutator identity to fixed external
polynomial states. The identity and classical convergence are separate
inputs. No product of limiting forms is taken. -/
theorem commutator {κ : Type} [DecidableEq κ] [Finite κ] {I : ℕ → Type}
    (N : ℕ → ℕ) [∀ j, NeZero (N j)] (hN : Tendsto N atTop atTop)
    (J : ∀ j, Finset (I j)) (d : ∀ j, I j → ℂ) (l : ∀ j, I j → List (Label (Site (N j)) κ))
    (D : ℕ) (hD : ∀ j, ∀ i ∈ J j, (l j i).length ≤ D)
    (f : Phase κ → ℂ) (hf : ∀ q, SmoothPeriodic q →
      Tendsto (fun j => value (J j) (d j) (l j) (sampled (N j) q)) atTop (𝓝 (f q)))
    (A B : ℕ → Op Frequency κ)
    (hAB : ∀ᶠ j in atTop, A j * B j - B j * A j =
      Complex.I • (frame (N j)).quantum (J j) (d j) (l j)) :
    ∃ L : Form Frequency κ, Encodes scale (data f) L ∧
      ∀ u v, Tendsto (fun j => gram u ((A j * B j - B j * A j) v))
        atTop (𝓝 (Complex.I * L u v)) := by
  obtain ⟨L,hL,h⟩ := continuum N hN J d l D hD f hf
  refine ⟨L,hL,?_⟩
  intro u v
  refine ((h u v).const_mul Complex.I).congr' ?_
  filter_upwards [hAB] with j hj
  rw [hj,LinearMap.smul_apply,gram_smul_right]

/-- For the normalized trace component, a constant wave and any infinite
sequence of distinct nonzero waves suffice for the two-mode test. -/
theorem trace_test {κ : Type} [DecidableEq κ] (i : κ)
    {f : Phase κ → ℂ} {B : Form Frequency κ} (hB : Encodes scale (data f) B)
    (h : ∀ j : ℕ, Trace.TwoWaves scale (data f) 0
      (fun r => if r = 0 then (j:ℤ)+1 else 0) i) : ¬BoundedColumn B 1 := by
  apply Trace.unbounded hB 0 (fun j r => if r = 0 then (j:ℤ)+1 else 0) i _ _ h
  · intro j k hj
    have he := congrFun hj 0
    simp at he
    exact he
  · intro j hj
    have he := congrFun hj 0
    simp at he
    omega

#print axioms side_tendsto
#print axioms odd_cube
#print axioms commutator
#print axioms trace_test
end ADM.SplitWick.Wave.Cube
