import OscillatorADMTransport

/-! # Choosing the polynomial orders before all compact patches -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Smoothing
open Set
open Classical


def slope (m c : ℝ) (σ₀ : R) (p : P) (σ r : R) :=
  (-Complex.I/(c:ℂ)) • embed (generator m (rate r σ) (onCore m c σ₀ σ p))

/-- A finite degree pointwise approximation, ready to be made cylindrical.
Control of the action here holds for every bounded multiplier L. It is
independent of the direction of the derivative test. -/
structure Stage (m c : ℝ) (σ₀ : R) (p : P) (K : Band) (M δ : ℝ) where
  run : R → P
  jet : R → R → P
  finite : ∀ {F}, Cyl F → Section (fun σ => run (F σ))
  deriv : ∀ σ r : R, HasDerivAt (fun t : ℝ => embed (run (σ+t • r))) (embed (jet σ r)) 0
  value : ∀ x : Sample K M,
    ‖embed (run x.σ) - embed (onCore m c σ₀ x.σ p)‖ < δ
  first : ∀ x : Sample K M,
    ‖embed (jet x.σ x.r) - slope m c σ₀ p x.σ x.r‖ < δ
  action : ∀ x : Sample K M,
    ‖embed (generator m x.r (run x.σ)) - embed (generator m x.r (onCore m c σ₀ x.σ p))‖ < δ

theorem stage_exists (m c : ℝ) (σ₀ : R) (p : P) (K : Band) (M δ : ℝ) (hd : 0 < δ) :
    Nonempty (Stage m c σ₀ p K M δ) := by
  obtain ⟨A⟩ := state_family K m c σ₀ p
  have a := A.tracks M
  have b := A.first M
  have d := a.apply_generator m (Sample.directions K M)
  obtain ⟨j,h,k,g⟩ := ((a.strong δ hd).and ((b.strong δ hd).and (d.strong δ hd))).exists
  exact ⟨⟨A.value j,A.slope j,A.finite j,fun σ r => (A.germ j σ r).deriv,
    h,fun x => by simpa only [slope,map_smul] using k x,g⟩⟩

def size (n : ℕ) := (n:ℝ)+1
def tol (n : ℕ) := 1/size n
theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol size; positivity
def band (n : ℕ) : Band where
  lo := tol n
  hi := size n
  positive := tol_pos n
  ordered := by
    have a : 1 ≤ size n := by unfold size; simp
    exact (one_div_le_one_div_of_le one_pos a).trans (by simpa using a)

theorem enough (K : Band) (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, tol n ≤ ε ∧ K.interval ⊆ (band n).interval ∧ M ≤ size n := by
  have a : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have b : Tendsto size atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [a.eventually (ge_mem_nhds he),a.eventually (ge_mem_nhds K.positive),
    b.eventually (eventually_ge_atTop K.hi),b.eventually (eventually_ge_atTop M)]
    with n e u v w
  exact ⟨e,Icc_subset_Icc u v,w⟩

variable (m c : ℝ) (σ₀ : R) (p : P)

def stage (n : ℕ) : Stage m c σ₀ p (band n) (size n) (tol n) :=
  Classical.choice (stage_exists _ _ _ _ _ _ _ (tol_pos n))

def trial (n : ℕ) (σ : R) :=
  (stage m c σ₀ p n).run ((smoothMap n).map σ)

theorem allowed (n : ℕ) : Section (trial m c σ₀ p n) :=
  (stage m c σ₀ p n).finite (smoothMap n).finite

theorem trial_derivative (n : ℕ) (σ r : R) :
    derivative (trial m c σ₀ p n) σ r =
      embed ((stage m c σ₀ p n).jet ((smoothMap n).map σ) ((smoothMap n).map r)) := by
  simp only [derivative,trial,map_add,map_smul]
  exact ((stage m c σ₀ p n).deriv _ _).deriv

#print axioms stage_exists
#print axioms enough
#print axioms allowed
#print axioms trial_derivative
end Smoothing
end ADM.Quantum.HalfFock.Oscillator.Approx
