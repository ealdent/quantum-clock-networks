import TorusPressureRest

/-! # An exact cubic probe of the continued Einstein energy on the full label space -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Pressure
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

def panel (ha : Window u a) (g : Fin 5) (j : Site) :
    Signal.Panel g j (fun m => symbol b ρ ha m s) u.hw (compactSet s a)
      (s,0,0) (Signal.shearQ ρ g) (Signal.shearP ρ g)
      (Signal.waveQ b j 0) (Signal.waveQ b j 1) (Signal.waveP b j 0) (Signal.waveP b j 1) := by
  have hr : |s-s| ≤ a := by rw [sub_self,abs_zero]; exact ha.pos.le
  have nh : 0 ≤ hs ρ g := by unfold hs; positivity
  have nw : 0 ≤ ws b j := by unfold ws; positivity
  refine {
    y := y b ρ ha.pos g j s
    h := h (s:=s) b ρ ha.pos g
    w := w (s:=s) b ρ ha.pos j
    C := 1 + hs ρ g + ws b j
    pos := by positivity
    smooth := fun x hx => (ha.analytic x hx).contDiffAt
    compact := compact s a
    center := ?_
    measurable := fun m _ => symbol_measurable b ρ ha hr m
    bounded := fun m _ => ⟨ha.major,global_bound b ρ ha hr m⟩
    remainder := rest_limit b ρ ha.pos g j
    exact_h := fun z => (exact_slots (s:=s) b ρ ha.pos g j z).mono fun _ hv => hv.1
    exact_w := fun z => (exact_slots (s:=s) b ρ ha.pos g j z).mono fun _ hv => hv.2
    small_h := fun _ hm => small_shear b ρ ha.pos g hm (by linarith)
    small_w := fun _ hm => small_wave b ρ ha.pos j hm (by linarith)
    rectangle := ?_
    eval := ?_ }
  · have hv : (s,0,0) ∈ domain s a := Metric.mem_closedBall_self ha.pos.le
    simpa only [center] using mem_compactSet hv
  · intro m _ z r t h1 h2
    rw [← rectangle_eq]
    exact mem_compactSet (move_mem g j h1 h2 (data_mem b ρ ha.pos hr m z))
  · intro m _ z r t h1 h2
    rw [symbol_eq,data_change b ρ g j ha.pos m z (h1.imp_right Or.inl) h2,rectangle_eq]

#print axioms panel

end ADM.Quantum.TorusAtlas.Clip.Pressure
