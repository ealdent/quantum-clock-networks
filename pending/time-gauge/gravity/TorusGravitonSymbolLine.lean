import TorusGravitonSymbolSplit

/-! # An exact path for restoring both traveling amplitudes inside the clipped chart -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff ComplexConjugate
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open LatticeAtlas (site envelope envelope_pos coefficient)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord wave tone_apply weakCoord weaken)
open TorusAtlas.Clip (Plane Slots sqLength Window domain domain_iff data rawQ rawP sumLabel diffLabel)
open Noise (phasePoint energy point_mem clock_value)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m M C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d : ChartState} {i : Site} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def restore (i : Site) (x : Coord) (t : ℝ) := mute i x + t • part i x

theorem restore_selected (i : Site) (x : Coord) (k : Fin 2) (t : ℝ) :
    (restore i x t).2 (idx i k) = t * x.2 (idx i k) := by
  simp [restore,mute_selected,part_selected]

theorem restore_other (x : Coord) (t : ℝ) {j : Index} (h : site j ≠ i) :
    (restore i x t).2 j = x.2 j := by simp [restore,mute_other _ h,part_other _ h]

theorem restore_hom (i : Site) (x : Coord) (t : ℝ) :
    (restore i x t).1 = x.1 := by simp [restore,mute_hom,part_hom]

theorem restore_read (i : Site) (x : Coord) (t : ℝ) (k : Fin 2) :
    bandRead (restore i x t) (.inr i) k = t * bandRead x (.inr i) k := by
  simp only [bandRead,coefficient,restore_selected]
  ring

theorem mute_restore (i : Site) (x : Coord) (t : ℝ) :
    mute i (restore i x t) = mute i x := by
  have h : part i (restore i x t) = t • part i x := by
    simp only [part,restore_read,smul_add,mul_smul]
  rw [mute,h,restore,add_sub_cancel_right]

theorem restore_le {x : Coord} (i : Site) (h : ‖x.2‖ ≤ a) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(restore i x t).2‖ ≤ a := by
  have ha := (norm_nonneg _).trans h
  refine (BoundedContinuousFunction.norm_le ha).mpr (fun j => ?_)
  by_cases hj : site j = i
  · rw [as_site hj,restore_selected,norm_mul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((x.2.norm_coe_le_norm _).trans h)
  rw [restore_other _ _ hj]
  exact (x.2.norm_coe_le_norm j).trans h

def line (i : Site) (d : ChartState) (t : ℝ) : ChartState :=
  (d.1,restore i d.2.1 t,restore i d.2.2 t)

def direction (i : Site) (d : ChartState) : ChartState :=
  (0,part i d.2.1,part i d.2.2)

theorem line_mem (i : Site) (hd : d ∈ domain s a) (ht : t ∈ Icc (0:ℝ) 1) :
    line i d t ∈ domain s a := by
  obtain ⟨hr,⟨h₁,h₂⟩,h₃,h₄⟩ := domain_iff.mp hd
  rw [domain_iff,line]
  simp only [restore_hom]
  exact ⟨hr,⟨h₁,restore_le i h₂ ht⟩,h₃,restore_le i h₄ ht⟩

theorem line_zero (i : Site) (d : ChartState) : line i d 0 = freeze i d := by
  simp [line,restore,freeze]

theorem line_one (i : Site) (d : ChartState) : line i d 1 = d := by
  simp [line,restore,mute]

theorem line_deriv (i : Site) (d : ChartState) (t : ℝ) :
    HasDerivAt (line i d) (direction i d) t := by
  have h (x : Coord) : HasDerivAt (restore i x) (part i x) t := by
    unfold restore
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (part i x)).const_add (mute i x)
  exact (hasDerivAt_const t d.1).prodMk ((h d.2.1).prodMk (h d.2.2))

theorem line_size (i : Site) (d : ChartState) (ht : t ∈ Icc (0:ℝ) 1) :
    sizeTT (line i d t) ≤ sizeTT d := by
  refine Real.sqrt_le_sqrt ?_
  rw [mass_split i (line i d t),mass_split i d,
    show freeze i (line i d t) = freeze i d by simp [freeze,line,mute_restore]]
  have he : pairSquare (line i d t) (.inr i) = t^2 * pairSquare d (.inr i) := by
    simp only [pairSquare,bandSquare,line,restore_read,mul_pow,mul_add]
  rw [he]
  have hh : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  exact add_le_add le_rfl (mul_le_of_le_one_left (pairSquare_pos _ _) hh)

#print axioms line_mem
#print axioms line_deriv
#print axioms line_size

end ADM.Quantum.Osgood.Pair
