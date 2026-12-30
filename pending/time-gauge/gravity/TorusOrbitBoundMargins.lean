import TorusOrbitBoundGraph

/-! # The clipping margin from ordinary coordinate coercivity -/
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
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)}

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

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N M A₀ L₀ : Differential} {i : Site} {x p : Slots} {J B : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

open TorusAtlas.Clip (identity_on)
variable {x₀ p₀ : Coord}


def bandWeight (v : Slots) : Band → ℝ
  | .inl g => |v.1 g|
  | .inr i => 2 * (|v.2 i 0| + |v.2 i 1|)

def margin (v w : Slots) (b : Band) := 2 * (bandWeight v b + bandWeight w b)

theorem margin_nonneg (v w : Slots) (b : Band) : 0 ≤ margin v w b := by
  cases b <;> simp only [margin,bandWeight] <;> positivity

theorem pair_square {x y v w B : ℝ}
    (hx : x^2 ≤ v*B) (hy : y^2 ≤ w*B) : (x+y)^2 ≤ 2*(v+w)*B := by
  linarith only [hx,hy,sq_nonneg (x-y)]

theorem SlotError.band {q q₀ : Coord} {K : Slots} {E : ℝ}
    (h : SlotError K (slots q - slots q₀) E) (he : 0 ≤ E) (b : Band) :
    bandGap q q₀ b ^ 2 ≤ bandWeight K b * E := by
  have hh {x w : ℝ} (h : x^2 ≤ w*E) : |x|^2 ≤ |w| * E := by
    rw [sq_abs]
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) he)
  cases b with
  | inl g => exact hh (h.1 g)
  | inr i => exact pair_square (hh (h.2 i 0)) (hh (h.2 i 1))

theorem jointGap_square {v w : Slots} {E : ℝ} {d z : ChartState}
    (hq : SlotError v (slots d.2.1 - slots z.2.1) E)
    (hp : SlotError w (slots d.2.2 - slots z.2.2) E) (he : 0 ≤ E) (b : Band) :
    jointGap d z b ^ 2 ≤ margin v w b * E :=
  pair_square (hq.band he b) (hp.band he b)

/-- The weight may grow polynomially in the physical frequency. The margin
recovers the inverse envelope squared in normalized chart coordinates. -/
def surplus (W : Band → ℝ) (v w : Slots) (M : Differential) (b : Band) :=
  (W b * magBand M b)^2 * margin v w b

def bulk (W : Band → ℝ) (r : ℝ) (L M M₀ A : Differential) (b : Band) :=
  (posBand (L - r • A) b ^ 2 + momBand A b ^ 2) +
    (magBand L b / W b)^2 + (W b * magBand (M - M₀ - A) b)^2

private theorem absorption {a l m r y j p E W : ℝ} (ha : 0 < a) (hW : 0 < W)
    (hp : 0 ≤ p) (hj : j^2 ≤ y*E) :
    p + 4 * (l*r) + 128/a * (l*m*j) ≤
      (2+64/a)*((p+(l/W)^2+(W*r)^2)+ E*((W*m)^2*y)) := by
  have hh : l*r = l/W*(W*r) := by field_simp
  have hm : l*m*j = l/W*((W*m)*j) := by field_simp
  rw [hh,hm]
  have hc := mul_le_mul_of_nonneg_left hj (sq_nonneg (W*m))
  have h₁ := mul_nonneg (show 0 ≤ 64/a by positivity) (sq_nonneg (l/W-(W*m)*j))
  have h₂ := mul_le_mul_of_nonneg_left hc (show 0 ≤ 64/a by positivity)
  have h₃ := mul_nonneg (show 0 ≤ 64/a by positivity) (add_nonneg hp (sq_nonneg (W*r)))
  rw [show (128:ℝ)/a = 2 * (64/a) by ring]
  linarith only [hp,h₁,h₂,h₃,hc,sq_nonneg (l/W - W*r),sq_nonneg ((W*m)*j)]

theorem graphCost_bound (ha : 0 < a) {W : Band → ℝ} (hW : ∀ b, 0 < W b)
    {v w : Slots} {E : ℝ} {d z : ChartState}
    (hq : SlotError v (slots d.2.1 - slots z.2.1) E)
    (hp : SlotError w (slots d.2.2 - slots z.2.2) E) (he : 0 ≤ E)
    (r : ℝ) (L M M₀ A : Differential) (b : Band) :
    graphCost a r d z L M M₀ A b ≤
      (2+64/a)*(bulk W r L M M₀ A b + E * surplus W v w M₀ b) :=
  absorption ha (hW b) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (jointGap_square hq hp he b)

#print axioms graphCost_bound
end ADM.Quantum.Osgood
