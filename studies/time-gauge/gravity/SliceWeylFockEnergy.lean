import SliceWeylFockBase

/-! # Positive-energy translations of the massless two-polarization field -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (basis basis_left)
open Particles (rot rot_continuous rot_zero rot_add jointly ket_coeff phase_zero)

def total (μ : Occ) : ℝ := (μ.map fun k => omega (code.symm k).1).sum
def charge (μ : Occ) : Momentum := (μ.map fun k => (code.symm k).1).sum

@[simp] theorem total_cons (k : Momentum) (μ : Occ) :
    total (k ::ₘ μ) = omega (code.symm k).1 + total μ := by
  rw [total,Multiset.map_cons,Multiset.sum_cons,total]

@[simp] theorem charge_cons (k : Momentum) (μ : Occ) :
    charge (k ::ₘ μ) = (code.symm k).1 + charge μ := by
  rw [charge,Multiset.map_cons,Multiset.sum_cons,charge]

theorem total_nonneg (μ : Occ) : 0 ≤ total μ := by
  apply Multiset.sum_nonneg
  intro i hi
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hi
  exact Real.sqrt_nonneg _

def timePhase (s : ℝ) (μ : Occ) := -(total μ * s)
def time (s : ℝ) : H →ₗᵢ[ℂ] H := rot (timePhase s)

def evolution (s : ℝ) : Pair.Op H := (time s).toContinuousLinearMap

theorem evolution_coeff (t : ℝ) (v : H) (μ : Occ) :
    evolution t v μ = phase (-(total μ * t)) * v μ := rfl

theorem law : GroupLaw evolution where
  joint := jointly (U:=time) (rot_continuous timePhase (by intro μ; unfold timePhase; fun_prop))
  zero := by
    apply ContinuousLinearMap.ext
    intro v
    change rot (timePhase 0) v = v
    rw [show timePhase 0 = 0 by funext μ; simp [timePhase],rot_zero]
  add t s := by
    apply ContinuousLinearMap.ext
    intro v
    change rot (timePhase (t+s)) v = rot (timePhase t) (rot (timePhase s) v)
    rw [← rot_add,show timePhase (t+s) = timePhase t + timePhase s by
      funext μ; rw [timePhase,Pi.add_apply,timePhase,timePhase]; ring]
  inner t x y := (time t).inner_map_map x y

theorem energy_coeff (v : ↥(GroupLaw.domain evolution)) (μ : Occ) :
    GroupLaw.energy evolution v μ = (total μ:ℂ) * v.val μ := by
  have h := (hasDerivAt_const (0:ℝ) (basis Momentum μ)).inner ℂ (GroupLaw.domain_deriv v)
  simp only [basis_left,inner_zero_left,add_zero,evolution_coeff] at h
  have h' := (((((hasDerivAt_id' (0:ℝ)).const_mul (total μ)).neg.ofReal_comp).mul_const
    Complex.I).cexp).mul_const (v.val μ)
  have he := h.unique h'
  change GroupLaw.velocity evolution v μ = _ at he
  simp only [Pi.neg_apply,mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
    mul_one,Complex.ofReal_neg] at he
  rw [GroupLaw.energy_eq,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,he]
  linear_combination -(total μ:ℂ) * v.val μ * Complex.I_mul_I

theorem energy_sum (x : ↥(GroupLaw.domain evolution)) :
    HasSum (fun μ => total μ * ‖x.val μ‖^2) (⟪x.val,GroupLaw.energy evolution x⟫_ℂ).re := by
  have h := (lp.hasSum_inner (𝕜:=ℂ) x.val (GroupLaw.energy evolution x)).mapL Complex.reCLM
  refine h.congr_fun fun μ => ?_
  rw [energy_coeff,RCLike.inner_apply,mul_assoc,mul_comm (x.val μ),Complex.conj_mul',
    ← Complex.ofReal_pow,← Complex.ofReal_mul]
  rfl

theorem lower_energy : GroupLaw.Lower evolution 0 := by
  intro x
  rw [zero_mul]
  exact (energy_sum x).nonneg (fun μ => mul_nonneg (total_nonneg μ) (sq_nonneg _))

theorem vacuum_fixed (s : ℝ) : evolution s (j vacuum) = j vacuum := by
  apply lp.ext
  funext μ
  rw [evolution_coeff,vacuum,Particles.vacuum,ket_coeff]
  split
  · subst μ
    simp [total]
  · rw [mul_zero]

def spacePhase (d : X) (μ : Occ) := angle (charge μ) d
def space (d : X) : H →ₗᵢ[ℂ] H := rot (spacePhase d)

theorem space_entry (d : X) (v : H) (μ : Occ) :
    space d v μ = phase (angle (charge μ) d) * v μ := rfl

theorem space_joint : Continuous (fun p : X × H => space p.1 p.2) :=
  jointly (U:=space) (rot_continuous spacePhase (by
    intro μ
    unfold spacePhase angle
    fun_prop))

theorem space_add (d e : X) (v : H) : space (d+e) v = space d (space e v) := by
  unfold space
  rw [← rot_add]
  exact congrArg (fun f => rot f v) (funext fun μ => angle_add (charge μ) d e)

theorem space_period (d : X) (i : Fin 3) (v : H) :
    space (d + Pi.single i (2*π)) v = space d v := by
  rw [space_add]
  apply congrArg (space d)
  apply lp.ext
  funext μ
  have he : angle (charge μ) (Pi.single i (2*π)) = ((charge μ) i:ℝ)*(2*π) := by
    simp [angle,Pi.single_apply]
  rw [space_entry,he,phase,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_mul,
    Complex.ofReal_ofNat,mul_assoc,Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem time_space (s : ℝ) (d : X) (v : H) :
    time s (space d v) = space d (time s v) := by
  unfold time space
  rw [← rot_add,add_comm,rot_add]

theorem space_vacuum (x : X) : space x (j vacuum) = j vacuum := by
  apply lp.ext
  funext μ
  rw [space_entry,vacuum,Particles.vacuum,ket_coeff]
  split
  · subst μ
    simp [charge,angle]
  · rw [mul_zero]

/-- The sign is Heisenberg on fields. The state group is `exp(-itH)`. -/
def move (s : ℝ) (x : X) : D →ₗᵢ[ℂ] D := Particles.turn (timePhase (-s) + spacePhase x)

theorem move_apply (s : ℝ) (x : X) (v : D) :
    j (move s x v) = evolution (-s) (space x (j v)) :=
  rot_add _ _ _

def shift (t : ℝ) (x : X) (a : Mode → ℂ) (k : Mode) :=
  phase (omega k.1 * t + angle k.1 x) * a k

variable {a b : Mode → ℂ}

theorem shift_sum (t : ℝ) (x : X) (ha : Summable (fun k => ‖a k‖^2)) :
    Summable (fun k => ‖shift t x a k‖^2) := by
  simpa only [shift,norm_mul,phase_norm,one_mul] using ha

theorem covariant (t : ℝ) (x : X) (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2))
    (h : ∀ k, b k = phase (omega k.1 * t + angle k.1 x) * a k) (v : D) :
    move t x (field a ha v) = field b hb (move t x v) := by
  apply j.injective
  exact Particles.field_turn (φ:=timePhase (-t) + spacePhase x)
    (ω:=fun k => omega (code.symm k).1 * t + angle (code.symm k).1 x)
    (by intro k μ; simp only [Pi.add_apply,timePhase,spacePhase,total_cons,charge_cons,angle_plus]; ring)
    (reindex_sum ha) (reindex_sum hb) (fun k => h (code.symm k)) v

theorem field_shift (t : ℝ) (x : X) (ha : Summable (fun k => ‖a k‖^2)) (v : D) :
    evolution (-t) (space x (j (field a ha v))) =
      j (field (shift t x a) (shift_sum t x ha) (move t x v)) := by
  rw [← move_apply,covariant t x ha (shift_sum t x ha) (fun _ => rfl)]

#print axioms law
#print axioms lower_energy
#print axioms space_period
#print axioms field_shift
end ADM.Slice.Tidal.Fock
