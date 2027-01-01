import GowdyCrossControl

/-! # Uniform boundedness on compact positive strips and characteristic differences -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real
variable {u v w : Bundle} {l r s B D K : ℝ}

theorem OnStrip.bounded (hu : OnStrip u l r) :
    ∃ B : ℝ, 0 ≤ B ∧ BoundedBy u l r B := by
  choose m hm using fun i => (isCompact_Icc (a := l) (b := r) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2*π))).exists_bound_of_continuousOn
      ((hu.cont i).mono (Set.prod_mono (Set.Subset.refl _) (subset_univ _)))
  obtain ⟨B,hB⟩ := Finite.bddAbove_range m
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro i t x ht
  obtain ⟨y,hy,he⟩ := (hu.periodic i t ht).exists_mem_Ico₀ Real.two_pi_pos x
  change u i (t,x) = u i (t,y) at he
  rw [he,←Real.norm_eq_abs]
  exact (hm i (t,y) ⟨ht,hy.1,hy.2.le⟩).trans
    ((hB (mem_range_self i)).trans (le_max_left _ _))

theorem OnStrip.sub (hu : OnStrip u l r) (hv : OnStrip v l r) : OnStrip (u-v) l r where
  cont i := (hu.cont i).sub (hv.cont i)
  periodic i t ht x := by
    exact congrArg₂ (· - ·) (hu.periodic i t ht x) (hv.periodic i t ht x)

theorem Along.sub {g h : Bundle} (hu : Along u g l r) (hv : Along v h l r) :
    Along (u-v) (g-h) l r :=
  fun i t x ht => (hu i t x ht).sub (hv i t x ht)

theorem OnStrip.const (f : Profile) (hf : Initial f) :
    OnStrip (fun i p => f i p.2) l r where
  cont i := ((hf.1 i).comp continuous_snd).continuousOn
  periodic i _ _ := hf.2 i

#print axioms OnStrip.bounded
#print axioms OnStrip.sub
#print axioms Along.sub
#print axioms OnStrip.const

end ADM.Gowdy.Cross.Char
