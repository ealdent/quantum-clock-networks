import SlicePointerSlab
import SlicePointerTrials

/-! # Uniform operational distinction and sample size on the vacuum metric -/
noncomputable section
namespace ADM.Slice.Pointer
open Pair ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate InnerProduct Real
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000


open Quantum Filter Set
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (meter speed speed_pos)
open AntiWick.Infinite (neutral vacuum vacuum_unit)
open Sharp.Free (path)
open TorusUnitary (Path)
open NeutralPoint (gain gain_pos)
open LocalForm (metric metric_self)
open Restart (atSlice Near)
variable {s c a p ε T h r t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
attribute [local instance] Quantum.TorusUnitary.Path.realE

open AntiWick.Infinite (Space)
open Plane (Reads Slab)
open Trial (law reject)
open LocalAction.Torus (chord)

/-- A fair-bit comparator calibrated at separation D. The same rejection
event serves under both hypotheses. -/
structure Contrast (P D : ℝ) : Prop where
  bounds : P ∈ Icc (0:ℝ) 1
  gap : D ≤ |P-1/2|
  positive : 0 < D
  errors : ∀ N : ℕ, 0 < N →
    (law N (1/2)).real (reject N D) ≤ 1/((N:ℝ)*D^2) ∧
    (law N P).real (reject N D)ᶜ ≤ 4/((N:ℝ)*D^2)

theorem Contrast.of_gap {P D : ℝ} (hp : P ∈ Icc (0:ℝ) 1) (hd : 0 < D)
    (hg : D ≤ |P-1/2|) : Contrast P D :=
  ⟨hp,hg,hd,fun _ hn => ⟨Trial.false_alarm hn hd,Trial.miss hn hd hp hg⟩⟩

theorem Contrast.budget {P D η : ℝ} (hc : Contrast P D) {N : ℕ}
    (hn : 0 < N) (hη : 0 < η) (hn' : 4/(η*D^2) ≤ (N:ℝ)) :
    (law N (1/2)).real (reject N D) ≤ η ∧ (law N P).real (reject N D)ᶜ ≤ η := by
  have hd := hc.positive
  have hb := (div_le_iff₀ (show 0 < η*D^2 by positivity)).mp hn'
  have hp : 0 < (N:ℝ)*D^2 := by positivity
  refine ⟨(hc.errors N hn).1.trans ((div_le_iff₀ hp).mpr ?_),
    (hc.errors N hn).2.trans ((div_le_iff₀ hp).mpr ?_)⟩ <;> linarith only [hb]

/-- Fixed preparation rule and controls. The time separation can depend on h.
The pulse-assisted discrimination cost has no additional h-dependent factor. -/
theorem experiment (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hb : WaveBounds u a) :
    ∃ p L : ℝ, 0 < |p| ∧ |p| < 1 ∧ 0 < L ∧ Near (fun h r t => r ≠ t →
      Contrast (boosted β ρ w h r t p) (L * |t-r|) ∧
      Contrast (direct β ρ w h r t p) (L/(a*|p|) * h * |t-r|)) := by
  obtain ⟨p,L,hp,hp',hL,hg⟩ := fixed β ρ w hb
  refine ⟨p,L,hp,hp',hL,(hg.and (Near.planck (q:=fun h => 0 < h)
    self_mem_nhdsWithin)).mono ?_⟩
  rintro h r t ⟨⟨hq,hb'⟩,hh⟩ hne
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  exact ⟨Contrast.of_gap (boosted_law β ρ w h r t p).1 (mul_pos hL hd) hq,
    Contrast.of_gap (direct_law β ρ w h r t p).1
      (mul_pos (mul_pos (div_pos hL (mul_pos w.pos hp)) hh) hd) hb'⟩

/-- The same experiment works for every pair of antipodal full-space slabs.
It evaluates an integrated full-product form on physically prepared states. -/
theorem separated (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hb : WaveBounds u a) :
    ∃ p L : ℝ, 0 < |p| ∧ |p| < 1 ∧ 0 < L ∧ Near (fun h r t => r ≠ t →
      ∀ {b d e : ℝ} {f g : ℝ → ℝ}, Slab f b d → Slab g (b+π) e →
        0 < Real.cos ((d+e)/2) ∧
        (∀ x y : X, f (x 0) ≠ 0 → g (y 0) ≠ 0 → Real.cos ((d+e)/2) ≤ chord x y) ∧
        ∃ Y Z : Op Space, Reads β ρ w h r f Y ∧ Reads β ρ w h t g Z ∧
          a*p/h * (gain s a r * gain s a t * slabForm β ρ w p h r Y Z) =
            4 * (boosted β ρ w h r t p - 1/2) ∧
          Contrast (boosted β ρ w h r t p) (L * |t-r|)) := by
  obtain ⟨p,L,hp,hp',hL,hg⟩ := experiment β ρ w hb
  refine ⟨p,L,hp,hp',hL,hg.mono ?_⟩
  intro h r t he hne b d e f g hf hg
  have hy := Plane.reads_strip β ρ w h r hf
  have hz := Plane.reads_strip β ρ w h t hg
  exact ⟨(Plane.slab_distance hf hg).1,(Plane.slab_distance hf hg).2,_,_,hy,hz,
    slab_boost hf hg hy hz p,(he hne).1⟩

#print axioms Contrast.budget
#print axioms experiment
#print axioms separated
end ADM.Slice.Pointer
