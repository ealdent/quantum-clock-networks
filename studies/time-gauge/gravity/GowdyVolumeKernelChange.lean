import GowdyVolumeKernelDensity

/-! # Off-diagonal data must change on every nontrivial area interval -/
noncomputable section
namespace ADM.Gowdy.VolumeKernel
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeProp VolumeGraph VolumeSharp VolumeGram
open scoped InnerProductSpace ComplexConjugate
variable {D h a b s p q : ℝ}

open VolumeLimit VolumeGramLaw
variable {F : ℕ → Plane → ℝ} {f : Plane → ℝ} {G : ℕ → Kernel} {g : Kernel}

open Weyl (phase)
variable {d : ℝ}

def Shift (g : Kernel) (a b d : ℝ) : Prop :=
  ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, g b p q = phase ((q-p)*d) * g a p q

def flight (a b d : ℝ) := 3/4*(b-a)+d

theorem Shift.density_eq (hs : Shift g a b d) (c : ℝ) :
    density (g b) b (c+flight a b d) = density (g a) a c := by
  unfold density
  congr 2
  apply setIntegral_congr_fun measurableSet_Icc
  intro p hp
  apply setIntegral_congr_fun measurableSet_Icc
  intro q hq
  dsimp only
  rw [hs p hp q hq,← mul_assoc,← Weyl.phase_add]
  congr 2
  unfold flight
  ring

theorem Window.shift (hw : Window f g) (hs : Shift g a b d)
    (ha : Distribution (fun x => f (a,x))) (hb : Distribution (fun x => f (b,x))) (c : ℝ) :
    f (b,c+flight a b d) = f (a,c) := by
  let r := flight a b d
  have eq (l : ℝ) : f (b,c+r) - f (b,l+r) = f (a,c) - f (a,l) := by
    rw [hw.integral,hw.integral,← intervalIntegral.integral_comp_add_right]
    simp_rw [show ∀ x : ℝ, density (g b) b (x+r) = density (g a) a x from hs.density_eq]
  have ht : Tendsto (fun l : ℝ => l+r) atBot atBot := by
    refine tendsto_atBot.2 fun x => ?_
    filter_upwards [eventually_le_atBot (x-r)] with y hy
    linarith
  have hb' := hb.bot.comp ht
  have hu := (tendsto_const_nhds (x := f (b,c+r))).sub hb'
  have hv := (tendsto_const_nhds (x := f (a,c))).sub ha.bot
  have hh := tendsto_nhds_unique (hu.congr eq) hv
  simpa only [sub_zero] using hh

theorem changed (hd : 0 ≤ D) (hf : Profile D f) (hs : Faster f) (hw : Window f g)
    (hg : Admissible (4*D) g) (hab : a < b) :
    ∃ p ∈ Icc (0:ℝ) 1, ∃ q ∈ Icc (0:ℝ) 1, p ≠ q ∧ g b p q ≠ g a p q := by
  obtain ⟨c,hc⟩ := distinct hd hf hs hab
  by_contra! h
  have hh : Shift g a b 0 := by
    intro p hp q hq
    rw [mul_zero,Weyl.phase_zero,one_mul]
    rcases eq_or_ne p q with he|he
    · subst q
      rw [(hg.normalized b).diag, (hg.normalized a).diag]
    · exact h p hp q hq he
  have he := hw.shift hh (volume_dist hf hd a) (volume_dist hf hd b) c
  exact hc.ne (by simpa [flight] using he)

#print axioms Shift
#print axioms flight
#print axioms Shift.density_eq
#print axioms Window.shift
#print axioms changed

end ADM.Gowdy.VolumeKernel
