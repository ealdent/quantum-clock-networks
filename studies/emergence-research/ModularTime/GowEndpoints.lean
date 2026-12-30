import ModularTime.GowInjective
import ModularTime.GowResolved

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

variable {u v : ℝ} {p q' : ℕ → ℝ} {j : ℕ → ℕ}

theorem Spectrum.positive (a : Spectrum s t p) : 0 < s ∧ 0 < t := by
  obtain ⟨_,_,_,⟨r⟩⟩ := a 0
  exact ⟨r.sp,r.tp⟩

theorem Spectrum.diagonal (a : Spectrum s s p) (n : ℕ) : p n = 1 := by
  obtain ⟨x,y,w,⟨r⟩⟩ := a n
  have i : x=1 := r.va.symm.trans r.vt
  have j : y=0 := neg_eq_zero.mp (r.ya.symm.trans r.yt)
  rw [w,i,j];norm_num

/-- Passive inference of both endpoint areas, including all exact
integer resonances. Only the normalized position variances of the
unchanged scaled Gaussian launch are used. -/
theorem passive (a : Spectrum s t p) (b : Spectrum u v q')
    (noise : Indistinguishable p q') :
    (s=u ∧ t=v) ∨ (s=t ∧ u=v) := by
  obtain ⟨i,j⟩ := a.positive
  obtain ⟨m,n⟩ := b.positive
  have s0 := inv_pos.mpr i
  have t0 := inv_pos.mpr j
  have u0 := inv_pos.mpr m
  have v0 := inv_pos.mpr n
  have e := start a b noise
  by_cases f : s=t
  · rw [f] at e
    exact Or.inr ⟨f,inv_injective ((sq_eq_sq₀ u0.le v0.le).mp (by linarith))⟩
  have r := phase_eq a b noise 1
  have k := phase_eq a b noise 2
  simp only [Nat.cast_one,one_mul] at r
  simp only [Nat.cast_ofNat] at k
  left
  rcases two_phase s0 u0 r k with w | ⟨x,y⟩
  · rw [w] at e
    exact ⟨inv_injective w,inv_injective ((sq_eq_sq₀ t0.le v0.le).mp (by linarith))⟩
  · obtain ⟨g,l⟩ := resolved_eq a b noise x y
    obtain ⟨z,h⟩ := direction s0 t0 u0 v0 e (fun ww => f (inv_injective ww)) g l
    exact ⟨inv_injective z,inv_injective h⟩

theorem identify (a : Spectrum s t p) (b : Spectrum u v p) :
    (s=u ∧ t=v) ∨ (s=t ∧ u=v) :=
  passive a b (by simp [Indistinguishable])

theorem exterior (a : Spectrum s t p) (b : Spectrum u v q')
    (eq : ∀ᶠ n in atTop, p n=q' n) :
    (s=u ∧ t=v) ∨ (s=t ∧ u=v) := by
  apply passive a b
  unfold Indistinguishable
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eq] with n hn
  simp [hn]

end ModularTime.Gowdy

