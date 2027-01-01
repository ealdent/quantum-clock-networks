import TorusDefectOmitted

/-! # The omitted translations are rotations with a bounded angular speed -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open LatticeAtlas (Sequence coefficient truncated)
variable (S : Finset Site) (j : I) (θ : ℝ)
def Spins (x y : Sequence) : Prop :=
  ∀ i, (fun k => y (idx i k)) =
    spin ((i.1.val j:ℝ)*step S θ i) (fun k => x (idx i k))

theorem peel (i : Site) (v : ℝ) (x y : Sequence)
    (he : (fun k => coefficient y (idx i k)) = spin v (fun k => coefficient x (idx i k))) :
    (fun k => y (idx i k)) = spin v (fun k => x (idx i k)) := by
  let e := LatticeAtlas.envelope (idx i 0)
  have h (z : Sequence) : (fun k => coefficient z (idx i k)) =
      e • (fun k => z (idx i k)) := by
    funext k
    have he : LatticeAtlas.envelope (idx i k) = e := by
      fin_cases k
      · rfl
      · exact AntiWick.Infinite.Packet.Cost.envelope_pair i
    simp only [coefficient,he,Pi.smul_apply,smul_eq_mul]
  rw [h,h,spin_scale] at he
  exact smul_right_injective _ (LatticeAtlas.envelope_pos (idx i 0)).ne' he

theorem spins (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : 0 < a) (r : ℝ) (z : Labels) :
    let x := data b ρ ha b.unit r z
    let y := data b ρ ha b.unit r (turn (omitted S j) θ z)
    Spins S j θ x.2.1.2 y.2.1.2 ∧ Spins S j θ x.2.2.2 y.2.2.2 := by
  intro x y
  have h (i : Site) :
      project {i} y = TorusQuantum.action (step S θ i • axis j) (project {i} x) :=
    partial_action S j θ b ρ ha r i z
  have he (i : Site) : LocalHessian.phase i.1.val (step S θ i • axis j) =
      (i.1.val j:ℝ) * step S θ i := by
    simpa [LocalHessian.phase] using LocalHessian.phase_axis i.1.val 0 j (step S θ i)
  let e (i : Site) : ↥({i} : Finset Site) := ⟨i,Finset.mem_singleton_self i⟩
  constructor
  · intro i
    apply peel
    have hc := congrArg (fun p => p.2.1.2 (e i)) (h i)
    change truncated {i} y.2.1.2 (e i) =
      LatticeChart.orbit (step S θ i • axis j) (truncated {i} x.2.1.2) (e i) at hc
    rw [spin_decode] at hc
    rw [← he]
    exact hc
  intro i
  apply peel
  have hc := congrArg (fun p => p.2.2.2 (e i)) (h i)
  change truncated {i} y.2.2.2 (e i) =
    LatticeChart.orbit (step S θ i • axis j) (truncated {i} x.2.2.2) (e i) at hc
  rw [spin_decode] at hc
  rw [← he]
  exact hc

#print axioms peel
#print axioms spins

end ADM.Quantum.TorusAtlas.Clip.Defect
