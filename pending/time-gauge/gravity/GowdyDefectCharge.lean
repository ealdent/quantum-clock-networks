import GowdyDefectMetric

/-! # A sharp charge cost on the vacuum family -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


open MeasureTheory

variable (A : ℝ) (n : ℕ) {t : ℝ}

theorem low_charge (ht : 0 < t) :
    charge (low A).q t = 2*Real.pi*J A := by
  rw [charge_eq (low A).regular (low A).greg (low A).solves ht]
  have h := jump_low A t 0
  rw [zero_add] at h
  linarith

theorem high_charge (ht : 0 < t) :
    charge (high A n).q t = -(2*Real.pi*J A) := by
  rw [charge_eq (high A n).regular (high A n).greg (high A n).solves ht]
  have h := jump_high A n t 0
  rw [zero_add] at h
  linarith

theorem neutral (ht : 0 < t) :
    charge (phi A n) t = 0 := by
  rw [charge_eq (smooth_phi A n).regular (smooth_gamma A n).regular (reduced A n) ht]
  have h := (toroidal_iff.mp (toroidal A n)).2 t ht 0
  rw [zero_add] at h
  exact sub_eq_zero.mpr h

theorem energy_cont {f : Field} (hf : Regular f) (ht : 0 < t) :
    Continuous fun x => energy f (t,x) :=
  continuous_iff_continuousAt.mpr fun x =>
    continuousAt_const.mul (((hf.xt (t,x) ht).continuousAt.pow 2).add
      ((hf.xx (t,x) ht).continuousAt.pow 2))

theorem null_square (f : Field) (z : Point) :
    energy f z + flux f z = z.1/2 * (dt f z + dx f z)^2 := by
  unfold energy flux
  ring

theorem minimal {f : Field} (hf : Regular f) (ht : 0 < t) :
    |charge f t| ≤ total (energy f) t 0 := by
  have hp : 0 ≤ 2*Real.pi := by positivity
  have he := (energy_cont hf ht).intervalIntegrable 0 (2*Real.pi) (μ:=volume)
  have hx := (flux_continuous hf ht).intervalIntegrable 0 (2*Real.pi) (μ:=volume)
  rw [charge,total,zero_add,abs_le']
  constructor
  · apply intervalIntegral.integral_mono_on hp hx he
    intro x _
    simp only [flux,energy]
    nlinarith [mul_nonneg ht.le (sq_nonneg (dt f (t,x) - dx f (t,x)))]
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_mono_on hp hx.neg he
  intro x _
  have hn := null_square f (t,x)
  exact neg_le_iff_add_nonneg.mpr (hn.ge.trans' (by dsimp; positivity))

theorem low_initial (x : ℝ) :
    dt (low A).q (1,x) = A * Real.cos x ∧ dx (low A).q (1,x) = A * Real.cos x := by
  rw [Pair.dt_q _ zero_lt_one,Pair.dx_q]
  simp [Pair.u,Pair.p,low,Mode.gradient,Mode.moment]

theorem high_initial (x : ℝ) :
    dt (high A n).q (1,x) = -A * Real.cos (K n*x) ∧
    dx (high A n).q (1,x) = A * Real.cos (K n*x) := by
  rw [Pair.dt_q _ zero_lt_one,Pair.dx_q]
  have hk := K_pos n
  simp [Pair.u,Pair.p,high,Mode.gradient,Mode.moment]
  field_simp

theorem initial_low_energy : total (energy (low A).q) 1 0 = 2*Real.pi * J A := by
  rw [← low_charge A zero_lt_one,total,zero_add,charge]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [energy,flux,(low_initial A x).1,(low_initial A x).2]
  ring

theorem initial_high_energy : total (energy (high A n).q) 1 0 = 2*Real.pi * J A := by
  rw [← neg_neg (2*Real.pi*J A),← high_charge A n zero_lt_one,total,zero_add,charge,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [energy,flux,(high_initial A n x).1,(high_initial A n x).2]
  ring

theorem optimal {f : Field} (hf : Regular f) (hc : charge f 1 = -charge (low A).q 1) :
    total (energy (high A n).q) 1 0 ≤ total (energy f) 1 0 := by
  have h := minimal hf zero_lt_one
  rw [hc,abs_neg,low_charge A zero_lt_one,abs_of_nonneg (by unfold J; positivity)] at h
  exact (initial_high_energy A n).le.trans h

theorem initial_energy : total (energy (phi A n)) 1 0 = 2*Real.pi * A^2 := by
  have h : (fun x => energy (phi A n) (1,x)) = fun x =>
      energy (low A).q (1,x) + energy (high A n).q (1,x) := by
    funext x
    simp only [energy,phi,Pair.dt_sum _ _ (1,x) zero_lt_one,Pair.dx_sum _ _ (1,x) zero_lt_one,
      Pi.add_apply,(low_initial A x).1,(low_initial A x).2,(high_initial A n x).1,
      (high_initial A n x).2]
    ring
  have h1 := initial_low_energy A
  have h2 := initial_high_energy A n
  simp only [total,zero_add] at h1 h2 ⊢
  rw [h, intervalIntegral.integral_add
    ((energy_cont (low A).regular zero_lt_one).intervalIntegrable _ _)
    ((energy_cont (high A n).regular zero_lt_one).intervalIntegrable _ _), h1,h2]
  unfold J
  ring

theorem initial_dx : dx (phi A n) (1,0) = 2*A := by
  rw [phi,Pair.dx_sum _ _ _ zero_lt_one,Pi.add_apply,(low_initial A 0).2,(high_initial A n 0).2]
  simp [two_mul]

theorem curved (ha : A ≠ 0) : CurvedSlices (phi A n) (gamma A n) := by
  apply (curved_iff_nonexceptional (smooth_phi A n) (smooth_gamma A n).regular (vacuum A n)
    (toroidal_iff.mp (toroidal A n)).1 zero_lt_one).mpr
  rintro ⟨a,b,_,he⟩
  have h : (fun x => phi A n (1,x)) = fun _ => a := funext fun x => (he x).1
  have hg := (smooth_phi A n).regular.x (1,0) zero_lt_one
  change HasDerivAt (fun x => phi A n (1,x)) (dx (phi A n) (1,0)) 0 at hg
  rw [h,initial_dx] at hg
  exact (mul_ne_zero two_ne_zero ha) (hg.unique (hasDerivAt_const _ _))

#print axioms high_charge
#print axioms neutral
#print axioms optimal
#print axioms initial_energy
#print axioms curved

end ADM.Gowdy.Defect
