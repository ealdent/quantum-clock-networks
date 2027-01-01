import SplitWickLimitFourier
import SplitWickLimitForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The real periodic Fourier regulator on fixed external waves -/
noncomputable section
namespace ADM.SplitWick.Wave.Cube
open Grid Filter Topology
open scoped Real ContDiff
set_option maxHeartbeats 750000
variable {κ : Type}

def scale : ℝ := Real.sqrt (1/2)

def siteScale (n : ℕ) : ℝ := Real.sqrt ((n:ℝ)^3/2)

theorem scale_sq : scale^2 = 1/2 := Real.sq_sqrt (by norm_num)

theorem siteScale_sq (n : ℕ) : (siteScale n)^2 = (n:ℝ)^3/2 :=
  Real.sq_sqrt (by positivity)

def frame (n : ℕ) [NeZero n] : Frame (Site n) Frequency where
  modes := modes n
  E x := wave (point x)
  s := scale
  t := siteScale n
  orth x y := by
    rw [scale_sq,orth,siteScale_sq]
    split <;> ring

theorem canonical (n : ℕ) [NeZero n] [DecidableEq κ] (x : Site n) (i : κ) :
    let F := (frame n).family κ
    F.φ (x,i,false) * F.φ (x,i,true) - F.φ (x,i,true) * F.φ (x,i,false) =
      (Complex.I * (n:ℂ)^3) • (1 : Op Frequency κ) := by
  dsimp only
  rw [Family.ccr,Frame.family_C,Frame.family_C,C_qp]
  have h : 2 * (siteScale n:ℂ)^2 = (n:ℂ)^3 := by
    rw [←Complex.ofReal_pow,siteScale_sq]
    push_cast
    ring
  rw [←h]
  rfl

theorem eventually_modes (N : ℕ → ℕ) [∀ j, NeZero (N j)] (h : Tendsto N atTop atTop)
    (T : Finset Frequency) : ∀ᶠ j in atTop, T ⊆ (frame (N j)).modes := by
  change ∀ᶠ j in atTop, ∀ k ∈ T, k ∈ modes (N j)
  rw [eventually_all_finset]
  intro k _
  simp only [mem_modes]
  rw [eventually_all]
  intro i
  filter_upwards [h.eventually (eventually_gt_atTop (2*(k i).natAbs))] with j hj
  omega

abbrev Phase (κ : Type) := (κ × Bool) → Point → ℝ

def shift (x : Point) (r : Frequency) : Point :=
  fun i => x i + r i * (2 * π)

def SmoothPeriodic (q : Phase κ) : Prop :=
  ∀ z, ContDiff ℝ ∞ (q z) ∧ ∀ x r, q z (shift x r) = q z x

theorem wave_smooth (k : Frequency) : ContDiff ℝ ∞ (fun x => wave x k) := by
  apply contDiff_prod
  intro i _
  have h : ContDiff ℝ ∞ (fun x : Point => (k i:ℝ) * x i) :=
    contDiff_const.mul (contDiff_apply ℝ ℝ i)
  exact h.cos.add h.sin

theorem wave_periodic (k : Frequency) (x : Point) (r : Frequency) :
    wave (shift x r) k = wave x k := by
  apply Finset.prod_congr rfl
  intro i _
  have h : (k i:ℝ) * shift x r i = (k i:ℝ) * x i + ((k i*r i:ℤ):ℝ) * (2*π) := by
    rw [shift,Int.cast_mul]
    ring
  rw [h,cas,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi,cas]

def synthesize (T : Finset Frequency) (q : Label (↥T) κ → ℝ) : Phase κ :=
  fun z x => ∑ k : T, wave x k * q (k,z)

theorem synthesize_smooth (T : Finset Frequency) (q : Label (↥T) κ → ℝ) :
    SmoothPeriodic (synthesize T q) := by
  intro z
  constructor
  · apply ContDiff.sum
    intro k _
    exact (wave_smooth k).mul contDiff_const
  intro x r
  simp only [synthesize,wave_periodic]

def sampled (n : ℕ) (q : Phase κ) (a : Label (Site n) κ) : ℝ := q a.2 (point a.1)

theorem sample_identity (n : ℕ) [NeZero n] (T : Finset Frequency) (q : Label (↥T) κ → ℝ) :
    (frame n).samples T q = sampled n (synthesize T q) := rfl

/-- Any classical functional defines the real test data by Fourier restriction. -/
def data (f : Phase κ → ℂ) : ClassicalData Frequency κ :=
  fun T q => f (synthesize T q)

/-- On a growing sequence of full cubes, classical convergence on real smooth
periodic fields gives convergence as sesquilinear forms on the common domain. -/
theorem continuum {I : ℕ → Type} [DecidableEq κ] [Finite κ]
    (N : ℕ → ℕ) [∀ j, NeZero (N j)] (hN : Tendsto N atTop atTop)
    (J : ∀ j, Finset (I j)) (d : ∀ j, I j → ℂ) (l : ∀ j, I j → List (Label (Site (N j)) κ))
    (D : ℕ) (hD : ∀ j, ∀ i ∈ J j, (l j i).length ≤ D)
    (f : Phase κ → ℂ) (hf : ∀ q, SmoothPeriodic q →
      Tendsto (fun j => value (J j) (d j) (l j) (sampled (N j) q)) atTop (𝓝 (f q))) :
    ∃ B : Form Frequency κ, Encodes scale (data f) B ∧
      Converges (fun j => (frame (N j)).quantum (J j) (d j) (l j)) B :=
  form_limit (fun j => frame (N j)) scale (Eventually.of_forall fun _ => rfl)
    J d l D hD (eventually_modes N hN) (data f)
    (fun T q => hf (synthesize T q) (synthesize_smooth T q))

#print axioms scale_sq
#print axioms siteScale_sq
#print axioms frame
#print axioms canonical
#print axioms eventually_modes
#print axioms wave_smooth
#print axioms wave_periodic
#print axioms synthesize_smooth
#print axioms sample_identity
#print axioms continuum
end ADM.SplitWick.Wave.Cube
