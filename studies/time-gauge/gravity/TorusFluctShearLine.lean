import TorusFluctShearZero

/-! # A straight shear path inside the full closed chart box -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Ball Coord shearUnit weaken weakCoord)
open TorusAtlas.Clip (Slots slots Window domain domain_iff data rawQ rawP single)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m B C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ : ChartState} {j : Fin 5} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def restore (j : Fin 5) (x : Coord) (t : ℝ) : Coord := mute j x + t • x.1 j • shearUnit j

theorem restore_self (j : Fin 5) (x : Coord) (t : ℝ) : (restore j x t).1 j = t * x.1 j := by
  simp [restore,mute_self,shearUnit]

theorem restore_other {k j : Fin 5} (x : Coord) (t : ℝ) (h : k ≠ j) :
    (restore j x t).1 k = x.1 k := by
  simp [restore,mute_other _ h,shearUnit,Pi.single_eq_of_ne h]

theorem restore_wave (j : Fin 5) (x : Coord) (t : ℝ) : (restore j x t).2 = x.2 := by
  simp [restore,shearUnit,mute]

theorem mute_restore (j : Fin 5) (x : Coord) (t : ℝ) : mute j (restore j x t) = mute j x := by
  refine Prod.ext ?_ (restore_wave j x t)
  funext k
  by_cases h : k = j
  · subst k; rw [mute_self,mute_self]
  rw [mute_other _ h,mute_other _ h,restore_other _ _ h]

theorem restore_one (j : Fin 5) (x : Coord) : restore j x 1 = x := by
  refine Prod.ext ?_ (restore_wave j x 1)
  funext k
  by_cases h : k = j
  · subst k; rw [restore_self,one_mul]
  exact restore_other x 1 h

theorem restore_le {x : Coord} (j : Fin 5) (h : ‖x.1‖ ≤ a) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(restore j x t).1‖ ≤ a := by
  have ha := (norm_nonneg _).trans h
  rw [pi_norm_le_iff_of_nonneg ha] at h ⊢
  intro k
  by_cases hk : k = j
  · subst k
    rw [restore_self,norm_mul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h j)
  rw [restore_other _ _ hk]
  exact h k

def line (j : Fin 5) (d : ChartState) (t : ℝ) : ChartState :=
  (d.1,restore j d.2.1 t,restore j d.2.2 t)

def direction (j : Fin 5) (d : ChartState) : ChartState :=
  (0,d.2.1.1 j • shearUnit j,d.2.2.1 j • shearUnit j)

theorem line_mem (j : Fin 5) (hd : d ∈ domain s a) (ht : t ∈ Icc (0:ℝ) 1) :
    line j d t ∈ domain s a := by
  obtain ⟨hr,⟨h₁,h₂⟩,h₃,h₄⟩ := domain_iff.mp hd
  rw [domain_iff,line]
  simp only [restore_wave]
  exact ⟨hr,⟨restore_le j h₁ ht,h₂⟩,restore_le j h₃ ht,h₄⟩

theorem line_zero (j : Fin 5) (d : ChartState) : line j d 0 = freeze j d := by
  simp [line,restore,freeze]

theorem line_one (j : Fin 5) (d : ChartState) : line j d 1 = d := by simp [line,restore_one]

theorem line_deriv (j : Fin 5) (d : ChartState) (t : ℝ) :
    HasDerivAt (line j d) (direction j d) t := by
  have h (x : Coord) : HasDerivAt (restore j x) (x.1 j • shearUnit j) t := by
    unfold restore
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x.1 j • shearUnit j)).const_add
      (mute j x)
  exact (hasDerivAt_const t d.1).prodMk ((h d.2.1).prodMk (h d.2.2))

theorem line_size (j : Fin 5) (d : ChartState) (ht : t ∈ Icc (0:ℝ) 1) :
    sizeTT (line j d t) ≤ sizeTT d := by
  refine Real.sqrt_le_sqrt ?_
  rw [mass_split j (line j d t),mass_split j d,
    show freeze j (line j d t) = freeze j d by simp [freeze,line,mute_restore]]
  simp only [line,restore_self,mul_pow]
  have hh : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) hh))
    (mul_le_of_le_one_left (sq_nonneg _) hh)

#print axioms line_mem
#print axioms line_deriv
#print axioms line_size

end ADM.Quantum.Osgood.Noise
