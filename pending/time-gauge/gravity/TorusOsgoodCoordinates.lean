import TorusOsgoodTailEntry

/-! # Arbitrary frozen exterior coordinates and the low derivative problem -/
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


/-- Full weakened chart argument at the given section, including time. -/
def point (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (S : Finset Site) (t : ℝ) (x : Mode S → ℂ) : ChartState :=
  weaken (cutoff S (data frame ρ w.pos frame.unit (time s a (s+t)) (put (embed S) 0 x)))

theorem point_at (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (S : Finset Site) (t : ℝ) (z : AllMode → ℂ) :
    point frame ρ w S t (z ∘ embed S) =
      weaken (cutoff S (data frame ρ w.pos frame.unit (time s a (s+t)) z)) := by
  rw [point, sample_base (β:=frame) rfl,sample_base (β:=frame) rfl,put_comp]

theorem point_eq (hb : frame.width = β.width) (ρ : TorusQuantum.Width)
    (w : Window u a) (S : Finset Site) (t : ℝ) (x : Mode S → ℂ) :
    point frame ρ w S t x =
      ((time s a (s+t),0,0) : ChartState) + sample β ρ a S (frame.unit • x) := by
  rw [point,sample_base hb,put_comp]

theorem point_mem (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (S : Finset Site) (t : ℝ) (x : Mode S → ℂ) :
    point frame ρ w S t x ∈ compactSet s a :=
  TorusAtlas.Clip.mem_compactSet (TorusAtlas.Clip.cutoff_mem _
    (TorusAtlas.Clip.data_mem frame ρ w.pos (time_mem w.pos s (s+t)) _ _))

theorem point_slice (hb : frame.width = β.width) (ρ : TorusQuantum.Width)
    (w : Window u a) (h : R ⊆ S) (t : ℝ) (z : Mode S → ℂ) :
    ∃ y : ChartState, point frame ρ w S t ∘ put (modeIn h) z =
      fun x => y + sample β ρ a R (frame.unit • x) := by
  refine ⟨point frame ρ w S t z - point frame ρ w R t (z ∘ modeIn h) +
    ((time s a (s+t),0,0) : ChartState),?_⟩
  funext x
  let Z := put (embed S) 0 z
  have hz : Z ∘ embed S = z := put_comp _ _ _
  have hk : Z ∘ embed R = z ∘ modeIn h := by
    funext i
    rw [Function.comp_apply,← AntiWick.Infinite.embed_grow h i]
    exact put_image _ _ _ _
  have e := congrArg weaken
    (complement_data (frame:=frame) ρ w.pos h (time s a (s+t)) Z x)
  rw [map_sub,map_sub,← point_at frame ρ w S,← point_at frame ρ w R,
      ← point_at frame ρ w S,← point_at frame ρ w R,embed_put h,hz,hk,put_comp (embed R) Z x] at e
  rw [Function.comp_apply,add_assoc,← point_eq hb ρ w R t x]
  exact sub_eq_iff_eq_add.mp e

/-- The outer section enters through the base point in the compact set,
never through a derivative of its high coordinates. -/
theorem low_point_cap (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (R : Finset Site) :
    ∃ M, ∀ (frame : ScaleTT.Frame), frame.width = β.width →
      ∀ (S : Finset Site) (h : R ⊆ S) (t : ℝ) (z : Mode S → ℂ),
        JetCap univ (point frame ρ w S t ∘ put (modeIn h) z) M frame.unit := by
  obtain ⟨A,hA⟩ := sample_cap β ρ w.pos R
  refine ⟨A*1 + A*1*1,?_⟩
  intro frame hb S h t z
  obtain ⟨y,he⟩ := point_slice hb ρ w h t z
  rw [he]
  exact (hA.comp (JetCap.dilate _ frame.positive.le)).shift y

#print axioms point_slice
#print axioms low_point_cap
end ADM.Quantum.Osgood
