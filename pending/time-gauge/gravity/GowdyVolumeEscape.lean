import GowdyVolumeEscapeMoment
import GowdyVolumeGraphRefine
import GowdyVolumePhysical

/-! # Clock concentration and necessary momentum growth on the cyclic gravity regulator -/
noncomputable section
namespace ADM.Gowdy.VolumeEscape
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing VolumeGraph VolumeRotor
open scoped InnerProductSpace ENNReal
variable {ι : Type*} {u : Filter ι} {N m : ι → ℕ} {δ hbar : ι → ℝ}
  [∀ i, NeZero (N i)] [∀ i, NeZero (m i)] (η : ι → ℝ)
  {a b : ℝ}
local notation "W" => fun i => (fixed (lattice (N i) (m i) (δ i) (η i) (hbar i)) : Type)
local notation "A" => fun i => regulator (N i) (m i) (δ i) (η i) (hbar i)
local notation "s" => fun i => (N i : ℝ)

local notation "Ag" => fun i => inferInstanceAs (NormedAddCommGroup (W i))
local notation "Ip" => fun i => inferInstanceAs (InnerProductSpace ℂ (W i))
local notation "Cp" => fun i => inferInstanceAs (CompleteSpace (W i))

theorem grows (h : Refines u N m δ hbar (fun _ => 0)) : @Grows ι W Ag Ip Cp u s A := by
  intro a b _
  obtain ⟨w,hw,he⟩ := h.span
  obtain ⟨v,hv,hh⟩ := h.quantum
  have ha : 0 < w/8 := by positivity
  refine ⟨meshGap (w/8) v a,meshGap_pos ha hv a,?_⟩
  filter_upwards [he,hh,h.sites.eventually (eventually_ge_atTop 2),
    h.mesh.eventually_lt_const ha] with i hi hi' hn hsmall t ht x
  have hd : 0 < δ i := pos_of_mul_pos_right (hw.trans_le hi) (Nat.cast_nonneg _)
  exact physical_mesh_lower (δ i) (η i) (hbar i) t ha hv hi' ht.1 hn hd
    hsmall.le (by linarith only [hi]) x

variable {η}

theorem scale_cost {xv : ∀ i : ι, Kin (W i)}
    (h : Refines u N m δ hbar (fun _ => 0)) (hab : a < b)
    (hx : ∀ᶠ i in u, ‖xv i‖ = 1) (hl : @LowerTight ι W Ag Ip Cp u A xv a) (hr : @UpperTight ι W Ag Ip Cp u A xv b)
    (hi : ∀ᶠ i in u, Integrable (fun k : ℝ => |k| * ‖(xv i k : W i)‖^2)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in u, d * (N i:ℝ) ≤ ∫ k : ℝ, |k| * ‖(xv i k : W i)‖^2 := by
  exact @linear_cost ι W Ag Ip Cp u A xv s a b (grows η h) (tendsto_natCast_atTop_atTop.comp h.sites) hab hx hl hr hi

theorem escapes {xv : ∀ i : ι, Kin (W i)}
    (h : Refines u N m δ hbar (fun _ => 0)) (hab : a < b)
    (hk : @Subcritical ι W Ag Ip u s xv) (hx : ∀ᶠ i in u, ‖xv i‖ = 1)
    (hl : @LowerTight ι W Ag Ip Cp u A xv a) (c : ℝ) :
    Tendsto (fun i => below (A i) (xv i) b c) u (𝓝 0) := by
  exact @future ι W Ag Ip Cp u A xv s a b (grows η h) (tendsto_natCast_atTop_atTop.comp h.sites) hab hk
    (hx.mono (fun _ hi => hi.le)) hl c

theorem clocks {xv : ∀ i : ι, Kin (W i)}
    (h : Refines u N m δ hbar (fun _ => 0)) (hk : @ScaleTight ι W Ag Ip u xv)
    (hx : ∀ᶠ i in u, ‖xv i‖ = 1) (hl : @Localized ι W Ag Ip Cp u A xv a) (p q : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in u, ∀ c ∈ Icc p q,
      1 - ε < ((crossing (A i) c).μ (xv i)).real
        (Ioc (a-M/(N i:ℝ)^2) (a+M/(N i:ℝ)^2)) := by
  exact @window ι W Ag Ip Cp u A xv s a ε (grows η h) (tendsto_natCast_atTop_atTop.comp h.sites) hk hx hl p q hε

#print axioms grows
#print axioms scale_cost
#print axioms escapes
#print axioms clocks

end ADM.Gowdy.VolumeEscape
