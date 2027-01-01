import TorusOrbitBoundProfile

/-! # Full-space control of an auxiliary cylinder at fixed widths -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}


theorem cylinder_bracket (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (t : ℝ) (z : Labels) (h : ContDiff ℝ 2 H.value) (hg : BddTwo H) :
    fullBracket (unitFrame β) ρ w t hg z = cylinderRate β ρ w t z H.value := by
  rw [fullBracket_formula]
  apply Finset.sum_congr rfl
  intro i _
  have hu : (unitFrame β).hbar = 1 := by simp [ScaleTT.Frame.hbar,unitFrame]
  have he : H.value =ᶠ[𝓝 (z ∘ embed R)] H.value := Filter.EventuallyEq.rfl
  rw [hu,germ_quadrature h he,germ_quadrature h he]

def Trial.observation (B : Trial T R) (frame : ScaleTT.Frame) (t : ℝ) : Probe AllMode :=
  ((B.val t).dilate frame.unit).extend (embed R)

def Trial.change (B : Trial T R) (frame : ScaleTT.Frame) (t : ℝ) : Probe AllMode :=
  ((B.rate t).dilate frame.unit).extend (embed R)

def Trial.zcost (B : Trial T R) :=
  ‖Complex.ofRealCLM‖ * B.cost + ‖Complex.ofRealCLM‖ * B.cost * B.cost

theorem Trial.zjet (B : Trial T R) (ht : |t| ≤ T) :
    JetCap univ (B.val t).env.val B.zcost 1 :=
  (JetCap.clm Complex.ofRealCLM).comp (B.jet t ht)

def Trial.symbolRate (B : Trial T R) (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) {t : ℝ} (ht : |t| ≤ T) :=
  unrestricted frame ρ w t ((B.zjet ht).probe.dilate frame.positive.le)

theorem Trial.total_eq (B : Trial T R) (hb : frame.width = β.width)
    (ρ : TorusQuantum.Width) (w : Window u a) (ht : |t| ≤ T) (z : Labels) :
    (B.change frame t).value z + (B.symbolRate frame ρ w ht).value z =
      B.total β ρ w ht (frame.unit • z) := by
  dsimp only [symbolRate,unrestricted,total]
  rw [bracket_units hb ρ w t (B.zjet ht).probe,cylinder_bracket _ _ _ _ _ (B.jet t ht).contDiff (B.zjet ht).probe]
  rfl

theorem Trial.error (B : Trial T R) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) (w : Window u a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ frame : ScaleTT.Frame, frame.width = β.width →
      ∀ t (ht : |t| ≤ T), ‖bracket frame.hbar (clockK frame ρ w t).op
        (B.observation frame t).op - (B.symbolRate frame ρ w ht).op‖ ≤ M*frame.hbar := by
  obtain ⟨j,hj,h⟩ := unrestricted_commutator β ρ w R
  let k := jetRate (Mode R) (B.zcost*1+B.zcost*1*1)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  refine ⟨j*k,mul_nonneg hj hk,fun frame hb t ht => ?_⟩
  exact h frame hb t k hk ((B.zjet ht).probe.dilate frame.positive.le)
    (profile_cost (B.zjet ht) frame.positive.le)

theorem Trial.deriv (B : Trial T R) (frame : ScaleTT.Frame) (ht : |t| ≤ T)
    (x : Fock AllMode) : HasDerivAt (fun l => (B.observation frame l).op x)
      ((B.change frame t).op x) t := by
  obtain ⟨M,hM⟩ := B.slo t ht
  exact probe_deriv (B.observation frame) (B.change frame t)
    (hM.mono fun _ h z => h (frame.unit • (z ∘ embed R)))
    (fun z => B.derivative _ ht (frame.unit • (z ∘ embed R))) x

#print axioms Trial.error
#print axioms Trial.deriv
end ADM.Quantum.Osgood
