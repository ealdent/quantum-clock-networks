import GowdyBeamRadius

/-! # Comparison with the Fourier coefficients of the exact Einstein solutions -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (Pair K low high)

variable {k A h : ℝ} {f : Pair k} {i : ℕ}

def coords (f : Pair k) (t : ℝ) : Label :=
  ⟨k * UV.y f.c t,UV.momentum f.c t,k * UV.y f.s t,UV.momentum f.s t⟩

theorem coords_action (hk : 0 < k) (t : Time) (f : Pair k) :
    Label.transfer (scaled k 1 t.val) (coords f 1) = coords f t.val := by
  have H (g : Mode k) :
      (scaled k 1 t.val).top (k*UV.y g 1) (UV.momentum g 1) = k*UV.y g t.val ∧
      (scaled k 1 t.val).bot (k*UV.y g 1) (UV.momentum g 1) = UV.momentum g t.val := by
    obtain ⟨hx,hp⟩ := scaled_action hk zero_lt_one t.property g
    simp only [Step.top,Step.bot,UV.v] at hx hp
    unfold Step.top Step.bot
    field_simp at hx hp
    constructor <;> linarith
  simp only [Label.transfer,coords,(H f.c).1,(H f.c).2,(H f.s).1,(H f.s).2]

theorem scale_transfer (a : ℝ) (M : Step) (v : Label) :
    Label.transfer M (scale a v) = scale a (Label.transfer M v) := by
  simp only [Label.transfer,Step.top,Step.bot,scale]
  congr 1 <;> ring

theorem scale_rot (a θ : ℝ) (v : Label) :
    Label.rot θ (scale a v) = scale a (Label.rot θ v) := by
  simp only [Label.rot,scale]
  congr 1 <;> ring

theorem symp_scale (a b : ℝ) (u v : Label) :
    Label.symp (scale a u) (scale b v) = a*b*Label.symp u v := by
  simp only [scale,Label.symp]
  ring

/-- Using the real Fourier basis with profile cos(kx)/√π, sin(kx)/√π. -/
structure Represents (A h : ℝ) (i : ℕ) {k : ℝ} (f : Pair k) : Prop where
  frequency : freq i = k
  initial : (data (idx h) (extent A h)).val i =
    scale (Real.sqrt Real.pi * R h / Real.sqrt k) (coords f 1)

theorem low_rep (A h : ℝ) : Represents A h 0 (low A) := by
  refine ⟨low_freq,?_⟩
  rw [low_data]
  simp [coords,scale,launch,low,UV.y,UV.momentum,extent,gain]
  constructor <;> ring

theorem high_rep (A h : ℝ) : Represents A h (idx h+1) (high A (idx h)) := by
  refine ⟨high_freq _,?_⟩
  have hk := wave_pos h
  unfold wave at hk
  rw [high_data]
  simp [coords,scale,launch,high,UV.y,UV.momentum,extent,gain]
  field_simp
  all_goals try simp

def translated (f : Pair k) (t : Time) (θ : ℝ) :=
  Label.rot (k*θ) (coords f t.val)

theorem Represents.propagate (d : Represents A h i f) (t : Time) (θ : ℝ) :
    center (idx h) (extent A h) t i θ =
      scale (Real.sqrt Real.pi * R h / Real.sqrt k) (translated f t θ) := by
  rw [center,d.initial,scale_transfer,scale_rot]
  change scale _ (Label.rot (freq i*θ) (Label.transfer (scaled (freq i) 1 t.val) _)) = _
  rw [d.frequency,coords_action (d.frequency ▸ freq_pos i)]
  rfl

def character (f : Pair k) (t : Time) (u : Label) (θ : ℝ) :=
  Real.sqrt Real.pi * Label.symp u (translated f t θ)

theorem Represents.phase (d : Represents A h i f) (hh : 0 < h) (t : Time) (u : Label) (θ : ℝ) :
    probePhase (idx h) (extent A h) t i (scaleProbe h i u) θ = character f t u θ := by
  have hr := R_pos hh
  have hk : 0 < k := d.frequency ▸ freq_pos i
  rw [probePhase,d.propagate,scaleProbe,d.frequency,symp_scale,character]
  field_simp

theorem Represents.small (d : Represents A h i f) (hh : 0 < h) (t : Time) (u : Label) (θ : ℝ) :
    probePhase (idx h) (extent A h) t i (smallProbe h i u) θ = character f t u θ / wave h := by
  have hr := R_pos hh
  have hw := wave_pos h
  have hk : 0 < k := d.frequency ▸ freq_pos i
  rw [probePhase,d.propagate,smallProbe,d.frequency,symp_scale,character]
  field_simp

#print axioms low_rep
#print axioms high_rep
#print axioms Represents.propagate
#print axioms Represents.phase

end ADM.Gowdy.Beam
