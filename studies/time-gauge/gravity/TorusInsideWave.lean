import TorusInsideWaveCenter

/-! # Eight exact interior data with a strictly signed three-wave contrast -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.InsideWave
open Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (band)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a d x y z : ℝ} {u : Atlas s c} {i j k : Site}

open Boundary (cube square)
open Short (Section Center choosePath sample)
open AntiWick.Infinite.Packet.Chart (canonical)

/-- True selects +1 and false selects -1 in each of the three independent slots. -/
abbrev Corner := Bool × Bool × Bool

def polarity : Bool → ℝ
  | true => 1
  | false => -1

theorem polarity_sq (w : Bool) : (polarity w)^2 = 1 := by cases w <;> norm_num [polarity]

theorem polarity_injective : Function.Injective polarity := by
  intro v w h
  cases v <;> cases w <;> norm_num [polarity] at *

def corner (i j k : Site) (d : ℝ) (w : Corner) : Coord × Coord :=
  point i j k d (polarity w.1) (polarity w.2.1) (polarity w.2.2)

def cornerLabel (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (i j k : Site) (d : ℝ)
    (w : Corner) : Labels := canonical b ρ (corner i j k d w).1 (corner i j k d w).2

def cornerEnergy (u : Atlas s c) (i j k : Site) (d : ℝ) (w : Corner) : ℝ :=
  u.H (s,corner i j k d w)

def alternating (f : Corner → ℝ) : ℝ :=
  ∑ w : Corner, polarity w.1 * polarity w.2.1 * polarity w.2.2 * f w

theorem alternating_cube (f : ℝ → ℝ → ℝ → ℝ) :
    alternating (fun w => f (polarity w.1) (polarity w.2.1) (polarity w.2.2)) = cube f := by
  simp only [alternating,Fintype.sum_prod_type,Fintype.sum_bool,polarity,cube,square]
  ring

theorem alternating_shift (f : Corner → ℝ) (r : ℝ) :
    alternating (fun w => f w - r) = alternating f := by
  simp only [alternating,Fintype.sum_prod_type,Fintype.sum_bool,polarity]
  ring

theorem contrast (u : Atlas s c) (i j k : Site) (d : ℝ) :
    alternating (cornerEnergy u i j k d) = cube (energy u i j k d) :=
  alternating_cube (energy u i j k d)

theorem Test.corner_injective (t : Test u a i j k d) : Function.Injective (corner i j k d) := by
  intro v w he
  have ex := congrArg (fun p : Coord × Coord => p.2.2 (idx i 1)) he
  have ey := congrArg (fun p : Coord × Coord => p.2.2 (idx j 1)) he
  have ez := congrArg (fun p : Coord × Coord => p.1.2 (idx k 1)) he
  simp [corner,momentum t.ij,position,t.ij.symm,t.pos.ne'] at ex ey ez
  exact Prod.ext (polarity_injective ex) (Prod.ext (polarity_injective ey) (polarity_injective ez))

theorem Test.at_corner (t : Test u a i j k d) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Corner) : Vertex t.window b ρ i j k d (polarity w.1) (polarity w.2.1) (polarity w.2.2) :=
  t.vertex b ρ (polarity_sq _) (polarity_sq _) (polarity_sq _)

theorem Test.label_injective (t : Test u a i j k d) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Function.Injective (cornerLabel b ρ i j k d) := by
  intro v w he
  have h := congrArg (data b ρ t.window.pos 1 s) he
  change data b ρ t.window.pos 1 s (label b ρ i j k d (polarity v.1) (polarity v.2.1)
      (polarity v.2.2)) = data b ρ t.window.pos 1 s
    (label b ρ i j k d (polarity w.1) (polarity w.2.1) (polarity w.2.2)) at h
  rw [(t.at_corner b ρ v).recover,(t.at_corner b ρ w).recover] at h
  exact t.corner_injective (congrArg Prod.snd h)

theorem Test.signed_samples (t : Test u a i j k d) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {J : Section} (hJ : Covers i j k J) :
    0 < leading u i j k * alternating (fun w => sample b ρ t.window J (cornerLabel b ρ i j k d w)) := by
  have he : (fun w => sample b ρ t.window J (cornerLabel b ρ i j k d w)) = cornerEnergy u i j k d :=
    funext fun w => (t.at_corner b ρ w).sample_eq hJ
  rw [he,contrast]
  exact t.signed

theorem Test.center (t : Test u a i j k d) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : ℝ → Section) (hJ : ∀ᶠ h in 𝓝[>] (0:ℝ), Covers i j k (J h)) (w : Corner) :
    Center (choosePath b ρ t.window J) s (cornerLabel b ρ i j k d w) (cornerEnergy u i j k d w) :=
  (t.at_corner b ρ w).center J hJ

/-- The triangle is chosen before the amplitude, frame, widths and sections.
Every sufficiently small positive amplitude realizes the same strict sign. -/
theorem three_wave (ha : Window u a) :
    ∃ i j k, Triad i j k ∧ leading u i j k ≠ 0 ∧
      Tendsto (fun d => alternating (cornerEnergy u i j k d) / d^3)
        (𝓝[≠] 0) (𝓝 (leading u i j k)) ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), Test u a i j k d ∧ Function.Injective (corner i j k d) ∧
        0 < leading u i j k * alternating (cornerEnergy u i j k d) ∧
        alternating (cornerEnergy u i j k d) ≠ 0 ∧
        ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width),
          Function.Injective (cornerLabel b ρ i j k d) ∧
          (∀ w : Corner, Vertex ha b ρ i j k d (polarity w.1) (polarity w.2.1) (polarity w.2.2)) ∧
          ∀ J : ℝ → Section, (∀ᶠ h in 𝓝[>] (0:ℝ), Covers i j k (J h)) →
            ∀ w : Corner, Center (choosePath b ρ ha J) s (cornerLabel b ρ i j k d w)
              (cornerEnergy u i j k d w) := by
  obtain ⟨i,j,k,tr,hn⟩ := triangle u
  refine ⟨i,j,k,tr,hn,?_,?_⟩
  · simp only [contrast]
    exact cube_limit ha tr.distinct.1 k
  filter_upwards [eventually_test ha tr hn] with d t
  rw [contrast]
  exact ⟨t,t.corner_injective,t.signed,t.nonzero,fun b ρ =>
    ⟨t.label_injective b ρ,t.at_corner b ρ,t.center b ρ⟩⟩

#print axioms alternating_cube
#print axioms alternating_shift
#print axioms Test.corner_injective
#print axioms Test.label_injective
#print axioms Test.signed_samples
#print axioms Test.center
#print axioms three_wave
end ADM.Quantum.TorusAtlas.Clip.InsideWave
