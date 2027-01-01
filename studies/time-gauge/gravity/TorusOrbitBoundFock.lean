import TorusOrbitBoundWitness

/-! # Auxiliary cylinders may move a vector out of the neutral space -/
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

def outerPoisson (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (h : R ⊆ S) (hg : BddTwo H) : Probe AllMode :=
  (poisson frame.hbar (generator frame ρ w S t) (enlarged (modeIn h) hg)).extend (embed S)

theorem outerPoisson.value (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (h : R ⊆ S) (hg : BddTwo H) (z : Labels) :
    (outerPoisson frame ρ w t h hg).value z =
      contraction frame ρ w hg (z ∘ embed R)
        (weaken (cutoff S (data frame ρ w.pos frame.unit (time s a (s+t)) z))) := by
  have he : (z ∘ embed S) ∘ modeIn h = z ∘ embed R :=
    funext fun i => congrArg z (AntiWick.Infinite.embed_grow h i)
  change (2/frame.hbar) * (ordered (generator frame ρ w S t)
    (enlarged (modeIn h) hg) (z ∘ embed S)).im = _
  rw [enlarged_ordered]
  simp only [contraction,gradient_eq,he,point_at]

theorem outerPoisson.error (t : ℝ) (h : R ⊆ S) (hg : BddTwo H)
    {j k : ℝ} (hj : 0 ≤ j) (hk : 0 ≤ k)
    (ha : ∀ z, secondCost (Finset.univ.map (modeIn h)) (generator frame ρ w S t) z ≤
      frame.hbar^2*j^2)
    (hb : ∀ z, secondCost Finset.univ hg.symbol z ≤ frame.hbar^2*k^2) :
    ‖bracket frame.hbar (clockPart frame ρ w S t).op (H.extend (embed R)).op -
        (outerPoisson frame ρ w t h hg).op‖ ≤ j*k*frame.hbar := by
  have hB : (H.extend (embed R)).op = ((enlarged (modeIn h) hg).toProbe.extend (embed S)).op := by
    apply Probe.same
    intro z
    exact congrArg H.value (funext fun i => congrArg z (AntiWick.Infinite.embed_grow h i).symm)
  rw [hB,(gen_lifts frame ρ w S t).op_eq]
  exact tower_bound (embed S) (generator frame ρ w S t) (enlarged (modeIn h) hg)
    frame.hbar_pos hj hk (enlarged_cyl _ _) ha
    (fun z => by rw [enlarged_cost]; exact hb _)

def unrestricted (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (hg : BddTwo H) : Probe AllMode where
  value := fullBracket frame ρ w t hg
  cap := (contraction_cap frame ρ w hg).choose
  bounded z := (contraction_cap frame ρ w hg).choose_spec _ _ (fullPoint_mem frame ρ w t z)
  measurable := ((fullBracket_joint frame ρ w hg).comp
    (continuous_const.prodMk continuous_id)).measurable

#print axioms outerPoisson.error
#print axioms unrestricted
end ADM.Quantum.Osgood
