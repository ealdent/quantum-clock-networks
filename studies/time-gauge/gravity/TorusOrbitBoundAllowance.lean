import TorusOrbitBoundTrack

/-! # A common time collar for every finite comparison -/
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

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

def unitTime : ChartState := (1,0,0)

def axisShift (t : ℝ) (d : ChartState) := d + t • unitTime

def stage (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (_w : Window u a)
    (R : Finset Site) (t : ℝ) (z : Mode R → ℂ) : ChartState :=
  ((s+t,0,0) : ChartState) + sample β ρ a R z

theorem stage_apply (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (R : Finset Site) (t : ℝ) (z : Labels) :
    stage β ρ w R t (z ∘ embed R) = weaken (cutoff R (data β ρ w.pos 1 (s+t) z)) := by
  have h := (sample_base (frame:=unitFrame β) (β:=β) rfl ρ w.pos (s+t) R z).symm
  rw [show (unitFrame β).unit = 1 by rfl,one_smul] at h
  exact h

theorem stage_inside (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (R : Finset Site) (ht : |t| ≤ a) (z : Mode R → ℂ) :
    stage β ρ w R t z ∈ compactSet s a := by
  rw [← put_comp (embed R) 0 z,stage_apply]
  exact mem_compactSet (cutoff_mem _ (data_mem β ρ w.pos
    (by simpa only [add_sub_cancel_left] using ht) _ _))

theorem stage_shift (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (R : Finset Site) (t l : ℝ) (z : Mode R → ℂ) :
    stage β ρ w R (t+l) z = axisShift l (stage β ρ w R t z) := by
  have h : ((s+(t+l),0,0) : ChartState) = ((s+t,0,0) : ChartState) + l • unitTime := by
    simp [unitTime,add_assoc]
  rw [stage,h,axisShift,stage,add_right_comm]

theorem smooth_collar (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (he : ∀ y ∈ compactSet s a, ContDiffAt ℝ 2 e y) :
    ∃ b > a, ∃ K : Set ChartState, IsCompact K ∧ (∀ y ∈ K, ContDiffAt ℝ 2 e y) ∧
      ∀ R t, |t| ≤ b → ∀ z, stage β ρ w R t z ∈ K := by
  let U := {y | ContDiffAt ℝ 2 e y}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hy =>
    ContDiffAt.eventually (show ContDiffAt ℝ 2 e _ from hy) (by norm_num)
  obtain ⟨δ,hδ,hU⟩ := (compact s a).exists_thickening_subset_open ho
    (show compactSet s a ⊆ U from fun _ h => he _ h)
  let p := fun z : ℝ × ChartState => axisShift z.1 z.2
  have hp : Continuous p := by unfold p axisShift; fun_prop
  refine ⟨a+δ/2,by linarith,p '' (Icc (-(δ/2)) (δ/2) ×ˢ compactSet s a),(isCompact_Icc.prod (compact s a)).image hp,?_,?_⟩
  · rintro _ ⟨⟨l,y⟩,⟨(hl : l ∈ Icc (-(δ/2)) (δ/2)),hy⟩,rfl⟩
    apply hU
    refine Metric.mem_thickening_iff.mpr ⟨y,hy,?_⟩
    change dist (y + l • unitTime) y < δ
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      show ‖unitTime‖ = 1 by simp [unitTime,Prod.norm_def],mul_one]
    linarith only [abs_le.mpr hl,hδ]
  · intro R t ht z
    have hh : |time 0 a t| ≤ a := by simpa using time_mem w.pos 0 t
    have hl : t - time 0 a t ∈ Icc (-(δ/2)) (δ/2) := by
      rw [time,zero_add,zero_sub,mem_Icc]
      rcases abs_le.mp ht with ⟨h₁,h₂⟩
      cases le_total t a with
      | inl h =>
        rw [min_eq_right h]
        rcases le_total (-a) t with h'|h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith
      | inr h =>
        rw [min_eq_left h,max_eq_right (by linarith [w.pos])]
        constructor <;> linarith
    refine ⟨(_, _),⟨hl,stage_inside β ρ w R hh z⟩,?_⟩
    exact (stage_shift β ρ w R _ _ z).symm.trans (by rw [add_sub_cancel])

#print axioms smooth_collar
end ADM.Quantum.Osgood
