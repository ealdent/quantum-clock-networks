import TorusStripeReadBracket
import TorusPacketCharge

/-! # A projected coherent preparation and physical concentration on the stripe -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 470000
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

open AntiWick.Infinite
open LatticeCharge (idx)

abbrev Preparation := ℝ → ↥AntiWick.Infinite.neutral

theorem center_support (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (s H p : ℝ)
    {i : Site} (hi : i ∉ stripeSites) (j : Bool) :
    center β ρ s H p (.inr (i,j)) = 0 := by
  have ht (k : Fin 2) : (data s H p).2.2.2 (idx i k) = 0 := by
    have he := congrArg (fun d : State => d.2.2.2 (idx i k))
      (retain_data (S:=stripeSites) (Finset.Subset.refl _) s H p)
    rw [cutoff_apply] at he
    change keep stripeSites _ _ = _ at he
    rw [keep_apply,if_neg (show LatticeAtlas.site (idx i k) ∉ stripeSites from hi)] at he
    exact he.symm
  have hz (k : Fin 2) : (data s H p).2.1.2 (idx i k) = 0 := rfl
  cases j <;> apply Complex.ext <;>
    simp [center,Packet.Chart.canonical_eq,Clip.encode,Clip.qr,Clip.pi,ht,hz]

theorem center_summable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (s H p : ℝ) :
    Packet.SquareSummable (center β ρ s H p) := by
  apply summable_of_ne_finset_zero (s:=Finset.univ.map (embed stripeSites))
  rintro (g|⟨i,b⟩) hn
  · exact (hn (Finset.mem_map.mpr ⟨.inl g,Finset.mem_univ _,rfl⟩)).elim
  · have hi : i ∉ stripeSites := fun h =>
      hn (Finset.mem_map.mpr ⟨.inr (⟨i,h⟩,b),Finset.mem_univ _,rfl⟩)
    simp [center_support β ρ s H p hi]

/-- The neutral projection uses the full displacement, for every h. -/
def input (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (s H p : ℝ) : Preparation :=
  Packet.Fixed.packet (center β ρ s H p) (center_summable β ρ s H p)

theorem input_localized (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (hd : Ball s u.t (data s H p)) :
    Localized (center β ρ s H p) (input β ρ s H p) :=
  Packet.Chart.fixed β ρ u hd (vacuum hd) (center_summable _ _ _ _ _)

theorem packet_start (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : Preparation) (h : ℝ) : packetState β ρ w ψ h 0 = ψ h := by
  rw [packetState,clockU,add_zero,TorusUnitary.Path.evolve_self]

/-- Fixed physical resolution and exact h-dependent dilation. -/
def quantized (β : ScaleTT.Frame) (D : Detector) (h : ℝ) :=
  (D.dilate (atPlanck β h).unit).act

theorem quantized_selfAdjoint (β : ScaleTT.Frame) (D : Detector) (h : ℝ) :
    IsSelfAdjoint (quantized β D h) := by
  let B := D.dilate (atPlanck β h).unit
  exact AntiWick.Infinite.physical_selfAdjoint B.value B.measurable B.bounded B.invariant

theorem quantized_limit (β : ScaleTT.Frame) {α : Labels} {ψ : Preparation}
    (hl : Localized α ψ) {D : Detector} (hd : Continuous D.value) :
    Tendsto (fun h => ‖quantized β D h (ψ h) - (D.value α:ℂ) • ψ h‖)
      (𝓝[>] 0) (𝓝 0) := by
  have he := hl.limit _ D.measurable D.bounded D.invariant hd.continuousAt
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [quantized,atPlanck_pos β (show 0 < h from hh)]
  rfl

variable {ψ : Preparation}

theorem full_zero (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : Fits a s H p) : (clock β ρ w).value (center β ρ s H p) = 0 := by
  change reading u (decode β ρ w _) = 0
  rw [h.launch β ρ w,reading_zero (h.inside w)]

theorem sensor_zero (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : Fits a s H p) (hS : stripeSites ⊆ S) :
    (sensor β ρ w S).value (center β ρ s H p) = 0 := by
  simp only [sensor,readSection,h.launch β ρ w,retain_data hS,reading_zero (h.inside w)]

theorem full_concentration (w : Window u a) (h : Fits a s H p)
    (hl : Localized (center β ρ s H p) ψ) :
    Tendsto (fun l => ‖quantized β (clock β ρ w) l (ψ l)‖) (𝓝[>] 0) (𝓝 0) := by
  have he := quantized_limit β hl (D:=clock β ρ w) (full_cont β ρ w)
  simpa only [full_zero β ρ w h,Complex.ofReal_zero,zero_smul,sub_zero] using he

theorem sensor_concentration (w : Window u a) (h : Fits a s H p) (hS : stripeSites ⊆ S)
    (hl : Localized (center β ρ s H p) ψ) :
    Tendsto (fun l => ‖quantized β (sensor β ρ w S) l (ψ l)‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,hA,_,_,ha⟩ := sensor_lift β ρ w S
  have he := quantized_limit β hl (ha.continuous hA)
  simpa only [sensor_zero β ρ w h hS,Complex.ofReal_zero,zero_smul,sub_zero] using he

#print axioms center_summable
#print axioms input_localized
#print axioms full_concentration
#print axioms sensor_concentration

end ADM.Quantum.TorusAtlas.Stripe
