import SplitWeakAxialProfile

/-! # Weak limits of exact continuum vacuum data on the flat spatial torus

The spatial metric stays fixed while the transverse momentum oscillates.
Its trace contains a nonzero constant contribution from the square of the wave.
All tests here use the smooth torus average, with no choice of a sampling grid.
-/
noncomputable section
namespace ADM.Split.WeakAxial
open SplitLimit TorusSpace Finset Filter SplitADM
open AxialData (Longitudinal smoothTrace smoothGeneral)
open Dispersion (cosProfile)
open scoped Topology BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 250000
set_option maxRecDepth 3000

def sequence (A : ℝ) (k : ℕ) : Data := AxialData.smooth 1 (profile A k) 0 1

def limitData (A : ℝ) : Data :=
  smoothGeneral 1 (algebraMap ℝ R (1/2 + A^2)) 0 0 1

theorem vacuum (A : ℝ) (k : ℕ) :
    (∀ f, Torus.flat.H (state (sequence A k)) (minimal 0) Torus.cell f = 0) ∧
    (∀ X, Torus.flat.D (state (sequence A k)) Torus.cell X = 0) :=
  AxialData.full_vacuum one_ne_zero (longitudinal A k)
    (show Longitudinal 0 from fun _ _ _ => by simp only [map_zero]) 1

/-- Convergence against every smooth test for each configuration and
momentum component. -/
theorem weak (A : ℝ) (f : R) (a : Slot × Bool) :
    Tendsto (fun k : ℕ => avg (f * sequence A k a)) atTop
      (𝓝 (avg (f * limitData A a))) := by
  rcases a with ⟨⟨i,j⟩,w⟩
  cases w
  · simp only [sequence,limitData,AxialData.smooth,smoothGeneral,Bool.false_eq_true,↓reduceIte]
    exact tendsto_const_nhds
  have hp := (trace_weak A (f * half R)).add (profile_weak A f)
  have hm := (trace_weak A (f * half R)).sub (profile_weak A f)
  simp only [add_zero,sub_zero] at hp hm
  simp only [sequence,limitData,AxialData.smooth,smoothGeneral,↓reduceIte,map_one,one_mul]
  have hplus : Tendsto (fun k => avg (f * (half R * smoothTrace 1 (profile A k) 0 +
      profile A k))) atTop (𝓝 (avg (f * (half R * algebraMap ℝ R (1/2 + A^2) + 0)))) := by
    simp only [add_zero,mul_add,map_add avg,←mul_assoc]
    exact hp
  have hminus : Tendsto (fun k => avg (f * (half R * smoothTrace 1 (profile A k) 0 -
      profile A k))) atTop (𝓝 (avg (f * (half R * algebraMap ℝ R (1/2 + A^2) - 0)))) := by
    simp only [sub_zero,mul_sub,map_sub avg,←mul_assoc]
    exact hm
  have hconst (c : R) : Tendsto (fun _ : ℕ => avg (f * c)) atTop
      (𝓝 (avg (f * c))) := tendsto_const_nhds
  fin_cases i <;> fin_cases j
  · exact hconst 1
  · exact hconst 0
  · exact hconst 0
  · exact hconst 0
  · exact hplus
  · exact hconst 0
  · exact hconst 0
  · exact hconst 0
  · exact hminus

/-- Smooth testing separates these smooth data. In particular the limit
cannot be changed on any component to recover a vacuum. -/
theorem weak_unique (A : ℝ) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {z : Data}
    (h : ∀ (f : R) (a : Slot × Bool), Tendsto (fun j => avg (f * sequence A (r j) a))
      atTop (𝓝 (avg (f * z a)))) : z = limitData A := by
  funext a
  let g := z a - limitData A a
  have he : avg (g * g) = 0 := by
    change avg (g * (z a - limitData A a)) = 0
    rw [mul_sub,map_sub,sub_eq_zero]
    exact tendsto_nhds_unique (h g a) ((weak A g a).comp hr)
  apply sub_eq_zero.mp
  apply eval_ext
  intro x
  rw [map_zero]
  change eval x g = 0
  by_contra hn
  have hpos := avg_pos_of_point (g * g)
    (fun y => by rw [map_mul]; exact mul_self_nonneg _) x
    (by rw [map_mul]; exact mul_self_pos.mpr hn)
  exact hpos.ne' he

theorem momentum_weak (A : ℝ) (f : R) (i j : I) :
    Tendsto (fun k : ℕ => avg (f * momentum (sequence A k) i j)) atTop
      (𝓝 (avg (f * momentum (limitData A) i j))) := by
  simp only [sequence,limitData,AxialData.momentum_smooth,AxialData.momentum_smoothGeneral,
    Pi.smul_apply,smul_eq_mul]
  exact weak A f ((i,j),true)

private theorem shift_sum (z : Data) (X : Vec R) :
    Torus.flat.D (state z) Torus.cell X =
      ∑ i, ∑ j, avg (lie chart X delta i j * momentum z i j) := by
  change avg (pair (momentum z) (lie chart X delta) + 0 * _) = _
  simp only [zero_mul,add_zero,pair,map_sum avg]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm]

/-- Flat-metric momentum constraints are linear in the momentum, so the
weak limit retains their vanishing for all smooth shifts. -/
theorem shift_limit (A : ℝ) (X : Vec R) :
    Torus.flat.D (state (limitData A)) Torus.cell X = 0 := by
  have h : Tendsto (fun k => Torus.flat.D (state (sequence A k)) Torus.cell X) atTop
      (𝓝 (Torus.flat.D (state (limitData A)) Torus.cell X)) := by
    simp only [shift_sum]
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j _
    exact momentum_weak A (lie chart X delta i j) i j
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun k => ((vacuum A k).2 X).symm)

theorem energy_limit (A : ℝ) :
    Torus.flat.energy (state (limitData A)) (minimal 0) =
      algebraMap ℝ R (-(A^2)) := by
  unfold limitData
  rw [AxialData.flat_energy (AxialData.metric_smoothGeneral _ _ _ _ _)]
  apply eval_ext
  intro x
  rw [AxialData.density_value]
  simp only [AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,map_zero]
  ring

/-- The normal residual is a spatially constant density, tested here
against an arbitrary smooth lapse. -/
theorem lapse_limit (A : ℝ) (f : R) :
    Torus.flat.H (state (limitData A)) (minimal 0) Torus.cell f = -(A^2) * avg f := by
  change avg (f * Torus.flat.energy (state (limitData A)) (minimal 0)) = _
  rw [energy_limit,mul_comm,←Algebra.smul_def,map_smul,smul_eq_mul]

theorem uniform_limit (A : ℝ) :
    Torus.flat.H (state (limitData A)) (minimal 0) Torus.cell 1 = -(A^2) := by
  rw [lapse_limit,avg_one,mul_one]

theorem uniform_negative {A : ℝ} (hA : A ≠ 0) :
    Torus.flat.H (state (limitData A)) (minimal 0) Torus.cell 1 < 0 := by
  rw [uniform_limit]
  exact neg_neg_of_pos (sq_pos_of_ne_zero hA)

/-- For nonzero amplitude no sequence of frequencies tending to infinity
can have a smooth weak limit satisfying even the unit-lapse constraint. -/
theorem no_vacuum_limit {A : ℝ} (hA : A ≠ 0) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (z : Data) (hz : Torus.flat.H (state z) (minimal 0) Torus.cell 1 = 0) :
    ¬ ∀ (f : R) (a : Slot × Bool), Tendsto (fun j => avg (f * sequence A (r j) a))
      atTop (𝓝 (avg (f * z a))) := by
  intro h
  rw [weak_unique A hr h] at hz
  exact (uniform_negative hA).ne hz

#print axioms sequence
#print axioms limitData
#print axioms vacuum
#print axioms weak
#print axioms weak_unique
#print axioms momentum_weak
#print axioms shift_limit
#print axioms energy_limit
#print axioms lapse_limit
#print axioms uniform_limit
#print axioms uniform_negative
#print axioms no_vacuum_limit

end ADM.Split.WeakAxial
