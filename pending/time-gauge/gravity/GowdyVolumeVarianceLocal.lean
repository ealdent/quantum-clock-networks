import GowdyVolumeVarianceBase

/-! # Locality for the six elementary rotor operators -/

noncomputable section
namespace ADM.Gowdy.VolumeVariance
open VolumeRotor VolumeGraph VolumeTrial
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

variable {N m : ℕ} [NeZero N] [NeZero m]
variable (δ η : ℝ) {i j : ZMod N}

theorem Q_diagonal (hij : i ≠ j) (g : ZMod m × ZMod m → ℝ) :
    Commute (Q N m δ η i) (diagonal (fun c => g (c j))) := by
  unfold Commute SemiconjBy
  ext x c
  simp only [ContinuousLinearMap.mul_apply,Q_apply,diagonal_apply,
    Function.update_of_ne hij.symm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [NeZero N] [NeZero m] in
private theorem update_add (hij : i ≠ j) (c : Config N m) (u z : ZMod m × ZMod m) :
    Function.update (c + kick j u) i z = Function.update c i z + kick j u := by
  funext k
  by_cases hk : k = i
  · rw [hk,Function.update_self,Pi.add_apply,Function.update_self,kick_apply,if_neg hij,add_zero]
  rw [Function.update_of_ne hk,Pi.add_apply,Pi.add_apply,Function.update_of_ne hk]

omit [NeZero N] [NeZero m] in
private theorem update_sub (hij : i ≠ j) (c : Config N m) (u z : ZMod m × ZMod m) :
    Function.update (c - kick j u) i z = Function.update c i z - kick j u := by
  funext k
  by_cases hk : k = i
  · rw [hk,Function.update_self,Pi.sub_apply,Function.update_self,kick_apply,if_neg hij,sub_zero]
  rw [Function.update_of_ne hk,Pi.sub_apply,Pi.sub_apply,Function.update_of_ne hk]

theorem Q_momentum (a hbar : ℝ) (hij : i ≠ j) (u : ZMod m × ZMod m) :
    Commute (Q N m δ η i) (momentum a hbar j u) := by
  unfold Commute SemiconjBy
  ext x c
  simp only [ContinuousLinearMap.mul_apply,Q_apply,momentum_apply,Pi.add_apply,
    Pi.sub_apply,kick_apply,if_neg hij,add_zero,sub_zero,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [update_add hij c u z,update_sub hij c u z]
  ring

variable (hbar : ℝ)
local notation "A" => lattice N m δ η hbar

theorem Q_q (hij : i ≠ j) : Commute (Q N m δ η i) ((A).q j) :=
  Q_diagonal (m := m) δ η hij (fun u => δ * (u.1.valMinAbs : ℝ))

theorem Q_ψ (hij : i ≠ j) : Commute (Q N m δ η i) ((A).ψ j) :=
  Q_diagonal (m := m) δ η hij (fun u => η * (u.2.valMinAbs : ℝ))

theorem Q_up (hij : i ≠ j) : Commute (Q N m δ η i) ((A).up j) :=
  Q_diagonal (m := m) δ η hij (fun u => Real.exp (δ * (u.1.valMinAbs : ℝ)))

theorem Q_down (hij : i ≠ j) : Commute (Q N m δ η i) ((A).down j) :=
  Q_diagonal (m := m) δ η hij (fun u => Real.exp (-(δ * (u.1.valMinAbs : ℝ))))

theorem Q_p (hij : i ≠ j) : Commute (Q N m δ η i) ((A).p j) :=
  Q_momentum (m := m) δ η δ hbar hij (1,0)

theorem Q_M (hij : i ≠ j) : Commute (Q N m δ η i) ((A).M j) :=
  Q_momentum (m := m) δ η η hbar hij (0,1)

#print axioms Q_diagonal
#print axioms Q_momentum
#print axioms Q_q
#print axioms Q_ψ
#print axioms Q_up
#print axioms Q_down
#print axioms Q_p
#print axioms Q_M

end ADM.Gowdy.VolumeVariance
