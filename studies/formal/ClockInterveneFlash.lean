import Formal.ClockInterveneClicks

/-! Both local clicks select the same level across the four systems. Compute the unconditioned probability directly, including every no-click outcome in the normalization. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
open scoped Classical
open Bridge Harmonics
variable {m l : ℕ}
def amplitude (m : ℕ) (q : Question l) (x : Four (Fin m)) :=
  Pulse.wave (phase P Q (tick m) q x.1) * wavePair x.1 * wavePair x.2

def aligned (m : ℕ) (x : Four (Fin m)) :=
  wavePair (order.symm x).1 * wavePair (order.symm x).2

theorem pure (m : ℕ) (q : Question l) :
    bench P Q (tick m) (target m) (target m) q = outer (amplitude m q) := by
  funext x y
  simp only [bench,tensor,withProgram,drive,Pulse.kick,target,outer,
    Function.comp_apply,amplitude,map_mul]
  ring

variable [NeZero m]

theorem event : (response m).E (true,true) = outer (aligned m) := by
  funext x y
  simp only [response,port,tensor,withProgram,asks,if_true,outer,aligned,target,map_mul]
  ring

theorem born (q : Question l) :
    proposed m q (true,true) =
    ‖∑ x, amplitude m q x * conj (aligned m x)‖^2 := by
  rw [proposed,Bridge.law,Detector.output,pure,event,← normSq_eq_norm_sq,
    ← ofReal_re (normSq _),← mul_conj]
  simp only [weight,outer,map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
  apply congrArg Complex.re
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [NeZero m] in
theorem inner (m : ℕ) (q : Question l) :
    (∑ x, amplitude m q x * conj (aligned m x)) =
      ((m:ℂ)⁻¹ * (m:ℂ)⁻¹) *
      ∑ j : Fin m, Pulse.wave (phase P Q (tick m) q (j,j)) := by
  rw [Fintype.sum_prod_type,mul_sum]
  rw [Fintype.sum_prod_type (α₁ := Fin m) (α₂ := Fin m)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [sum_eq_single (i,i)]
    · simp only [amplitude,aligned,wavePair,order,Equiv.coe_fn_symm_mk,if_true,map_mul]
      have e : amp (Fin m) * conj (amp (Fin m)) = (m:ℂ)⁻¹ := by simp [norm_amp]
      rw [← e]
      ring
    · intro x _ h
      by_cases k : x.1 = x.2
      · have p : i ≠ x.1 := fun z => h (Prod.ext z.symm (k.symm.trans z.symm))
        simp [aligned,wavePair,order,p]
      simp [amplitude,wavePair,k]
    simp
  · intro x _ e
    simp [amplitude,wavePair,Ne.symm e]
  simp

theorem on_diagonal (i : Fin l) :
    proposed m (i,i) (true,true) =
      if m ∣ i.val then 1/((m:ℝ)*m) else 0 := by
  let a : Fin m := ⟨i.val % m,Nat.mod_lt _ (NeZero.pos _)⟩
  have z (j : Fin m) : Pulse.wave (phase P Q (tick m) (i,i) (j,j)) =
      Ladder.χ a j * conj (Ladder.χ 0 j) := by
    have k : Ladder.χ (0 : Fin m) j = 1 := by
      simp [Ladder.χ,Ladder.mode,Pulse.wave]
    rw [k,map_one,mul_one,Ladder.χ,show a.val = i.val % m from rfl]
    rw [Ladder.reduce,Ladder.powers,Ladder.mode]
    congr 1
    simp only [phase,tick,P,Q,Nat.cast_mul]
    ring
  have g : a = 0 ↔ m ∣ i.val := by rw [Fin.ext_iff]; exact Nat.dvd_iff_mod_eq_zero.symm
  have p : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [born,inner]
  simp only [z,Ladder.orthogonality,diagOne,g]
  split
  · rw [mul_one,mul_assoc,inv_mul_cancel₀ p,mul_one,norm_inv,Complex.norm_natCast]
    rw [sq,one_div,mul_inv]
  simp

theorem initial [NeZero l] : 0 < proposed m ((0,0) : Question l) (true,true) := by
  rw [on_diagonal,Fin.val_zero,if_pos (dvd_zero _)]
  have u := NeZero.pos m
  positivity

theorem same_witness {s : ℕ} (n : 0 < s) (d : s < m) :
    proposed m ((⟨s,d⟩,⟨s,d⟩) : Question m) (true,true) = 0 := by
  rw [on_diagonal,if_neg (fun h => (Nat.not_le.mpr d) (Nat.le_of_dvd n h))]

end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
