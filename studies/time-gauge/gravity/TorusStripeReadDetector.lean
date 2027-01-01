import TorusStripeReadSmooth
import TorusOrbitBoundTrial
import TorusOrbitBoundQuantize
import TorusOrbitFlowCanonical

/-! # Infinite and finite-resolution physical curvature measurements -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 450000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)

open Clip (data_mem mem_compactSet cutoff_mem)
open AntiWick.Infinite (allMode_countable)

variable (β ρ w)

/-- The phase space label includes the standing-wave shear and wave pairs.
The detector is held fixed at reference scale s during the experiment. -/
def decode (z : Labels) := Clip.data β ρ w.pos 1 s z

theorem decode_mem (z : Labels) : decode β ρ w z ∈ Clip.domain s a :=
  data_mem β ρ w.pos (by simpa using w.pos.le) _ _

theorem recover {x y : Coord} (hx : ‖x‖ ≤ a/4) (hy : ‖y‖ ≤ a/4) :
    decode β ρ w (canonical β ρ x y) = (s,x,y) := by
  rw [AntiWick.Infinite.Packet.Chart.canonical_eq]
  exact Clip.recover (unitFrame β) ρ w hx hy s

def readSection (S : Finset Site) (z : Labels) :=
  reading u (cutoff S (decode β ρ w z))

def readFull (z : Labels) := reading u (decode β ρ w z)

theorem section_action (S : Finset Site) (j : I) :
    Invariant (AntiWick.Infinite.component j) (readSection β ρ w S) := by
  intro τ z
  exact reading_action (u:=u) (e:=project S (decode β ρ w z))
    (f:=project S (decode β ρ w (turn (AntiWick.Infinite.component j) τ z)))
    (τ • TorusSpace.axis j) ((w.inside _ (decode_mem β ρ w _)).truncate S)
    ((w.inside _ (decode_mem β ρ w _)).truncate S)
    (Clip.turned (unitFrame β) ρ w.pos S s j τ z)

theorem section_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : Finset Site in atTop, ∀ z, |readSection β ρ w S z - readFull β ρ w z| < ε := by
  filter_upwards [Clip.uniform_sections (inner_cont w) ε hε] with S hS z
  have he := hS _ (decode_mem β ρ w z)
  rw [Real.dist_eq,inner_eq,inner_eq] at he
  exact he

theorem section_point (z : Labels) :
    Tendsto (fun S => readSection β ρ w S z) atTop (𝓝 (readFull β ρ w z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [section_uniform β ρ w hε] with S hS
  rw [Real.dist_eq]
  exact hS z

theorem full_action (j : I) : Invariant (AntiWick.Infinite.component j) (readFull β ρ w) := by
  intro τ z
  exact tendsto_nhds_unique (section_point β ρ w _)
    ((section_point β ρ w z).congr fun S => (section_action β ρ w S j τ z).symm)

private theorem freeze_one {f : ℝ × Labels → ℝ} (h : Continuous f) :
    Continuous (fun z : Labels => f (1,z)) :=
  h.comp (continuous_const.prodMk continuous_id)

private theorem reading_continuous (w : Window u a) {Z : Type} [TopologicalSpace Z] (f : Z → State)
    (h : Continuous (fun z => weaken (f z))) (hm : ∀ z, f z ∈ Clip.domain s a) :
    Continuous (fun z => reading u (f z)) := by
  have h₀ := (inner_cont w).comp_continuous h (fun z => mem_compactSet (hm z))
  simpa only [Function.comp_def,inner_eq] using h₀

theorem full_cont : Continuous (readFull β ρ w) := by
  have h := reading_continuous w (fun y : ℝ × Labels => Clip.data β ρ w.pos y.1 s y.2)
    (Clip.data_cont β ρ w.pos s) (fun _ => data_mem β ρ w.pos (by simpa using w.pos.le) _ _)
  exact freeze_one h

theorem clock_cap (w : Window u a) :
    ∃ C : ℝ, ∀ y ∈ Clip.domain s a, |reading u y| ≤ C := by
  obtain ⟨C,hC⟩ := (Clip.compact s a).exists_bound_of_continuousOn (inner_cont w)
  exact ⟨C,fun _ hy => by simpa only [Real.norm_eq_abs,inner_eq] using hC _ (mem_compactSet hy)⟩

def clock : Detector := by
  letI := allMode_countable
  exact ⟨⟨readFull β ρ w,(full_cont β ρ w).measurable,(clock_cap w).choose,
    fun z => (clock_cap w).choose_spec _ (decode_mem β ρ w z)⟩,full_action β ρ w⟩

theorem section_stage (S : Finset Site) (z : Labels) :
    readSection β ρ w S z = innerClock u (stage β ρ w S 0 (z ∘ embed S)) := by
  rw [stage_apply,inner_eq,add_zero]
  rfl

theorem section_probe (S : Finset Site) :
    ∃ P : Probe (Mode S), BddTwo P ∧ ContDiff ℝ 2 P.value ∧
      P.value = innerClock u ∘ stage β ρ w S 0 := by
  obtain ⟨A,hA⟩ := smooth_trial β ρ w w.pos.le (inner_compact w) S
  have h : |(0:ℝ)| ≤ 0 := by simp
  exact ⟨A.val 0,(A.zjet h).probe,(A.jet 0 h).contDiff,(hA 0 h).1⟩

def sensor (S : Finset Site) : Detector := by
  let P := (section_probe β ρ w S).choose
  refine ⟨⟨readSection β ρ w S,?_,(clock_cap w).choose,
    fun z => (clock_cap w).choose_spec _ (cutoff_mem _ (decode_mem β ρ w z))⟩,
    section_action β ρ w S⟩
  have h : readSection β ρ w S = (P.extend (embed S)).value := by
    funext z
    rw [section_stage]
    change _ = P.value (z ∘ embed S)
    rw [show P.value = _ from (section_probe β ρ w S).choose_spec.2.2]
    rfl
  rw [h]
  exact (P.extend (embed S)).measurable

theorem sensor_lift (S : Finset Site) :
    ∃ P : Probe (Mode S), BddTwo P ∧ ContDiff ℝ 2 P.value ∧
      P.value = innerClock u ∘ stage β ρ w S 0 ∧ (sensor β ρ w S).Lifts (embed S) P := by
  obtain ⟨P,hP,hc,he⟩ := section_probe β ρ w S
  refine ⟨P,hP,hc,he,fun z => ?_⟩
  rw [he]
  exact section_stage β ρ w S z

theorem detector_limit {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : Finset Site in atTop, ∀ m : ℝ,
      ‖((sensor β ρ w S).dilate m).act - ((clock β ρ w).dilate m).act‖ ≤ ε := by
  filter_upwards [section_uniform β ρ w hε] with S hS m
  exact Detector.distance fun z => (hS (m • z)).le

#print axioms full_action
#print axioms full_cont
#print axioms sensor_lift
#print axioms detector_limit

end ADM.Quantum.TorusAtlas.Stripe
