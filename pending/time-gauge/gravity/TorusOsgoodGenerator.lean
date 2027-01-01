import TorusOsgoodCoordinates

/-! # Fixed-inner Hessian estimates for the actual reduced Hamiltonian -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

open TorusAtlas (weaken cutoff includeFinite)
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}


def einstein (u : Atlas s c) (x : ChartState) : ℂ := ((-4/c * u.hw x : ℝ) : ℂ)

theorem einstein_smooth (w : Window u a) {x : ChartState} (h : x ∈ compactSet s a) :
    ContDiffAt ℝ 2 (einstein u) x := by
  have hd : ContDiffAt ℝ 2 u.hw x := (w.analytic x h).contDiffAt
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul hd)

theorem einstein_cap (w : Window u a) : ∃ M, JetCap (compactSet s a) (einstein u) M 1 :=
  JetCap.compact (TorusAtlas.Clip.compact s a) (fun _ h => einstein_smooth w h)

def genProbe (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (S : Finset Site) (t : ℝ) : Probe (Mode S) where
  value x := (clockPart frame ρ w S t).value (put (embed S) 0 x)
  cap := (clockPart frame ρ w S t).cap
  bounded _ := (clockPart frame ρ w S t).bounded _
  measurable := by
    apply (clockPart frame ρ w S t).measurable.comp
    apply measurable_pi_lambda
    intro i
    by_cases hi : i ∈ range (embed S)
    · obtain ⟨j,rfl⟩ := hi
      simp only [put_image]
      exact measurable_pi_apply _
    simp only [put_outside _ _ _ hi]
    exact measurable_const

theorem gen_form (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (S : Finset Site) (t : ℝ) :
    (genProbe frame ρ w S t).env.val = einstein u ∘ point frame ρ w S t := rfl

theorem gen_lifts (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (S : Finset Site) (t : ℝ) :
    (clockPart frame ρ w S t).Lifts (embed S) (genProbe frame ρ w S t) := by
  intro z
  change (-4/c) * u.hw (weaken (cutoff S (data frame ρ w.pos frame.unit (time s a (s+t)) z))) =
    (-4/c) * u.hw (point frame ρ w S t (z ∘ embed S))
  rw [point_at]

theorem gen_low_cap (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (R : Finset Site) :
    ∃ M, ∀ (frame : ScaleTT.Frame), frame.width = β.width →
      ∀ (S : Finset Site) (h : R ⊆ S) (t : ℝ) (z : Mode S → ℂ),
        JetCap univ ((genProbe frame ρ w S t).env.val ∘ put (modeIn h) z) M frame.unit := by
  obtain ⟨A,hA⟩ := low_point_cap β ρ w R
  obtain ⟨B,hB⟩ := einstein_cap w
  refine ⟨B*A+B*A*A,?_⟩
  intro frame hb S h t z
  rw [gen_form,Function.comp_assoc]
  exact hB.chain (hA frame hb S h t z) (fun _ => point_mem _ _ _ _ _ _)

theorem gen_smooth (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (S : Finset Site) (t : ℝ) :
    BddTwo (genProbe frame ρ w S t) := by
  obtain ⟨A,hA⟩ := sample_cap frame ρ w.pos S
  obtain ⟨B,hB⟩ := einstein_cap w
  have he := (hA.comp (JetCap.dilate _ frame.positive.le)).shift
    ((time s a (s+t),0,0) : ChartState)
  have eq : point frame ρ w S t =
      fun z => ((time s a (s+t),0,0) : ChartState) + sample frame ρ a S (frame.unit • z) :=
    funext (point_eq (β:=frame) rfl ρ w S t)
  apply JetCap.probe (a:=B*(A*1+A*1*1) + B*(A*1+A*1*1)*(A*1+A*1*1)) (d:=frame.unit)
  rw [gen_form]
  exact hB.chain (by rw [eq]; exact he) (point_mem _ _ _ _ _)

def generator (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (S : Finset Site) (t : ℝ) := (gen_smooth frame ρ w S t).symbol

/-- The constant is independent of time, the outer section, and Planck's
constant when the circular and shear frame widths are fixed. -/
theorem generator_cost (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (R : Finset Site) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (frame : ScaleTT.Frame), frame.width = β.width →
      ∀ (S : Finset Site) (h : R ⊆ S) (t : ℝ) (z : Mode S → ℂ),
        secondCost (Finset.univ.map (modeIn h)) (generator frame ρ w S t) z ≤
          frame.hbar^2*b^2 := by
  obtain ⟨M,hM⟩ := gen_low_cap β ρ w R
  exact ⟨jetRate (Mode R) M, Real.sqrt_nonneg _,
    fun frame hb S h t z => JetCap.cost _ _ z (hM frame hb S h t z)⟩

#print axioms gen_lifts
#print axioms gen_low_cap
#print axioms generator_cost
end ADM.Quantum.Osgood
