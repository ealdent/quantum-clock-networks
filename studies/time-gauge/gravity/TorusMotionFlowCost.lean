import TorusMotionFlowSegment

/-! # A transverse energy and a ten-coordinate shear comparison -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

def qGap (d z : TorusAtlas.State) (j : Fin 5) := d.2.1.1 j - z.2.1.1 j
def pGap (d z : TorusAtlas.State) (j : Fin 5) := d.2.2.1 j - z.2.2.1 j
def shearGap (d z : TorusAtlas.State) : ℝ :=
  ∑ j, (qGap d z j ^ 2 + pGap d z j ^ 2)

/-- Cost on the strong chart at a chosen comparison point. -/
def cost (u : Atlas s c) (d z : TorusAtlas.State) := excess u d + shearGap d z

/-- A single function on the weak chart. Its scale argument supplies
the time for the moving comparison trajectory. -/
def energy (u : Atlas s c) (T ε : ℝ) (γ : ℝ → TorusAtlas.State) (d : TorusAtlas.State) :=
  u.hw d - u.hw (low d) + shearGap d (extendPath T ε γ (d.1-s))

def flowLow : TorusAtlas.State →L[ℝ] TorusAtlas.State := TorusAtlas.both 0

theorem flowLow_apply (d : TorusAtlas.State) : flowLow d = low d := rfl

theorem low_weaken (d : TorusAtlas.State) : low (weaken d) = low d := rfl

theorem weaken_low (d : TorusAtlas.State) : weaken (low d) = low d := by
  simp only [TorusAtlas.weaken,TorusAtlas.both_apply,low,map_zero]

theorem low_mem (hd : d ∈ domain s a) : low d ∈ domain s a := by
  obtain ⟨h₁,⟨h₂,h₃⟩,h₄,_⟩ := domain_iff.mp hd
  have ha := (norm_nonneg _).trans h₃
  exact domain_iff.mpr ⟨h₁,⟨h₂,by simpa [low] using ha⟩,h₄,by simpa [low] using ha⟩

theorem low_compact (hd : d ∈ domain s a) : low d ∈ compactSet s a := by
  simpa only [weaken_low] using mem_compactSet (low_mem hd)

theorem pure_low (hp : TorusAtlas.Homogeneous.Pure z) : low z = z := by
  exact Prod.ext rfl (Prod.ext (Prod.ext rfl hp.1.symm) (Prod.ext rfl hp.2.symm))

theorem energy_eval (u : Atlas s c) (T ε : ℝ) (γ : ℝ → TorusAtlas.State)
    (d : TorusAtlas.State) :
    energy u T ε γ (weaken d) = cost u d (extendPath T ε γ (d.1-s)) := by
  unfold energy cost excess
  rw [low_weaken,show u.H (low d) = u.hw (weaken (low d)) by rfl,weaken_low]
  rfl

theorem Segment.energy_at (h : Segment u a T ε γ) (ht : |t| ≤ T) (hs : d.1 = s+t) :
    energy u T ε γ (weaken d) = cost u d (γ t) := by
  rw [energy_eval,hs,add_sub_cancel_left,(h.agrees ht).eq_of_nhds]

theorem gap_nonneg (d z : TorusAtlas.State) : 0 ≤ shearGap d z :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem excess_le_cost (u : Atlas s c) (d z : TorusAtlas.State) :
    excess u d ≤ cost u d z := le_add_of_nonneg_right (gap_nonneg _ _)

theorem cost_zero (u : Atlas s c) (hp : TorusAtlas.Homogeneous.Pure z) :
    cost u z z = 0 := by
  simp only [cost,excess,pure_low hp,shearGap,qGap,pGap,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero,Finset.sum_const_zero]

namespace WaveBounds
variable (b : WaveBounds u a)
include b

theorem cost_nonneg (hd : d ∈ domain s a) (z : TorusAtlas.State) : 0 ≤ cost u d z :=
  (b.nonneg _ hd).trans (excess_le_cost _ _ _)

theorem gap_le (hd : d ∈ domain s a) (z : TorusAtlas.State) (j : Fin 5) :
    qGap d z j ^ 2 ≤ cost u d z ∧ pGap d z j ^ 2 ≤ cost u d z := by
  have hh : qGap d z j ^ 2 + pGap d z j ^ 2 ≤ shearGap d z :=
    Finset.single_le_sum (f:=fun i => qGap d z i ^ 2 + pGap d z i ^ 2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
  have hu := hh.trans (le_add_of_nonneg_left (b.nonneg _ hd))
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans hu,
    (le_add_of_nonneg_left (sq_nonneg _)).trans hu⟩

theorem gap_root (hd : d ∈ domain s a) (z : TorusAtlas.State) (j : Fin 5) :
    |qGap d z j| ≤ sqrt (cost u d z) ∧ |pGap d z j| ≤ sqrt (cost u d z) := by
  have hh {r E : ℝ} (hr : r^2 ≤ E) : |r| ≤ sqrt E := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hr
  exact ⟨hh (b.gap_le hd z j).1,hh (b.gap_le hd z j).2⟩

theorem low_distance (hd : d ∈ domain s a) (hz : TorusAtlas.Homogeneous.Pure z)
    (hs : d.1 = z.1) : ‖low d-z‖ ≤ sqrt (cost u d z) := by
  have hq : ‖d.2.1.1-z.2.1.1‖ ≤ sqrt (cost u d z) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      (Real.norm_eq_abs _).le.trans (b.gap_root hd z i).1
  have hp : ‖d.2.2.1-z.2.2.1‖ ≤ sqrt (cost u d z) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      (Real.norm_eq_abs _).le.trans (b.gap_root hd z i).2
  simp only [low,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,hz.1,hz.2,hs,sub_self,norm_zero,
    max_le_iff]
  exact ⟨Real.sqrt_nonneg _,⟨hq,Real.sqrt_nonneg _⟩,hp,Real.sqrt_nonneg _⟩

end WaveBounds

#print axioms Segment.energy_at
#print axioms WaveBounds.low_distance

end ADM.Quantum.Motion
