import TorusGravitonEdgeRead
import TorusGravitonEdgeGlobalResonance

/-! # Log scale, signed proper duration and the de Sitter calibration -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open Sample (Hilbert)
open Real (exp)
variable {s c a x t k q p h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N L : ℕ} {i : Site} {y : Hilbert}
  {z : ℂ} {ψ : ℝ → Hilbert}

variable {K P : Set Parameters}

/-- Offsets are log scale. At the de Sitter centre the signed Hubble
constant is -c/4, and the squared expansion fixes the cosmological constant. -/
def elapsed (p : Parameters) := p.2.2 - p.2.1
def duration (s : ℝ) (p : Parameters) := exp s * p.1 * elapsed p
def expansion (s : ℝ) (p : Parameters) := exp (-s) / p.1
def cosmological (s : ℝ) (p : Parameters) := 3 * expansion s p ^ 2

theorem geometric (hc : c ≠ 0) (s x t : ℝ) :
    let p := (scale s c,x,t)
    duration s p = (t-x) / (-c/4) ∧
    expansion s p = -c/4 ∧ cosmological s p = 3*c^2/16 := by
  have hd : expansion s (scale s c,x,t) = -c/4 := by
    simp only [expansion,scale]
    have h := Real.exp_pos (-s)
    field_simp
  refine ⟨?_,hd,?_⟩
  · simp only [duration,elapsed,scale,Real.exp_neg]
    have h := Real.exp_pos s
    field_simp
  · rw [cosmological,hd]
    ring

theorem duration_cont (s : ℝ) : Continuous (duration s) := by
  unfold duration elapsed
  fun_prop

theorem expansion_cont (s : ℝ) (hn : ∀ p ∈ K, p.1 ≠ 0) : ContinuousOn (expansion s) K :=
  continuous_const.continuousOn.div continuous_fst.continuousOn hn

theorem durations (w : Window u a) (ρ : TorusQuantum.Width)
    (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0) :
    Reads w ρ K K elapsed ∧ Reads w ρ K K (duration s) ∧
      Reads w ρ K K (fun p => |duration s p|) := by
  have h (p : Parameters) (he : p.2.1 = p.2.2) : elapsed p = 0 := sub_eq_zero.mpr he.symm
  refine ⟨reads_on w ρ hK hn hK Subset.rfl
    (continuous_snd.snd.sub continuous_snd.fst).continuousOn
    (fun p _ q _ hp hq => (h p hp).trans (h q hq).symm),?_,?_⟩
  · exact reads_on w ρ hK hn hK Subset.rfl (duration_cont s).continuousOn
      (by intro p _ q _ hp hq; simp [duration,h p hp,h q hq])
  · exact reads_on w ρ hK hn hK Subset.rfl (duration_cont s).abs.continuousOn
      (by intro p _ q _ hp hq; simp [duration,h p hp,h q hq])

theorem geometry (w : Window u a) (ρ : TorusQuantum.Width)
    (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0) (hP : IsCompact P)
    (hsub : P ⊆ K) (ha : ∀ p ∈ P, p.2.1 ≠ p.2.2) :
    Reads w ρ K P (fun p => exp (s+p.2.1)) ∧ Reads w ρ K P (fun p => exp (s+p.2.2)) ∧
    Reads w ρ K P (expansion s) ∧ Reads w ρ K P (cosmological s) := by
  have h (F : Parameters → ℝ) (hF : ContinuousOn F K) : Reads w ρ K P F :=
    reads_on w ρ hK hn hP hsub hF (fun _ _ q hq _ he => (ha q hq he).elim)
  exact ⟨h _ (by fun_prop),h _ (by fun_prop),h _ (expansion_cont s hn),
    h _ (continuousOn_const.mul ((expansion_cont s hn).pow 2))⟩

#print axioms geometric
#print axioms duration_cont
#print axioms expansion_cont
#print axioms durations
#print axioms geometry

end ADM.Quantum.Osgood.Pair.Edge
