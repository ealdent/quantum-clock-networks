import Formal.ClockInterveneSeedFejer

/-! One comparison with a new phase step gives a sampled Fejér kernel. The same yes-or-no measurement works for every setting, and each local operator preserves the specified energy. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
namespace Seed
open Internal Bridge
variable {I J O : Type} {m : ℕ}
open Pattern

def preparedWave (m n : ℕ) (x : Four (Fin m)) :=
  Pulse.wave (n * step m * (P x.1 + Q x.1)) * wavePair x.1 * wavePair x.2

theorem source (m n : ℕ) :
    turn (fun x => (P + Q : Port m → ℝ) x.1) (freshSource (Fin m)) (n*step m) =
      outer (preparedWave m n) := by
  funext x y
  simp only [turn,Pi.add_apply,Pulse.kick,freshSource,tensor,withProgram,preparedWave,outer,map_mul]
  ring

theorem on_twins (m n : ℕ) (i : Fin m) :
    Pulse.wave (n * step m * (P (i,i)+ Q (i,i))) = Ladder.mode (span m) i.val ^ n := by
  rw [Ladder.mode,← raised]
  simp only [step,P,Q]
  congr 1
  ring

theorem amplitude_sum (m n : ℕ) :
    ∑ x, preparedWave m n x * conj (aligned m x) =
      ((m:ℂ)⁻¹ * (m:ℂ)⁻¹) * ∑ j : Fin m, Ladder.mode (span m) j.val ^ n := by
  rw [Fintype.sum_prod_type,mul_sum]
  rw [Fintype.sum_prod_type (α₁ := Fin m) (α₂ := Fin m)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [sum_eq_single (i,i)]
    · rw [preparedWave,on_twins]
      simp only [aligned,wavePair,order,Equiv.coe_fn_symm_mk,if_true,map_mul]
      have e : amp (Fin m) * conj (amp (Fin m)) = (m:ℂ)⁻¹ := by simp [norm_amp]
      rw [← e]
      ring
    · intro x _ h
      by_cases k : x.1 = x.2
      · have p : i ≠ x.1 := fun z => h (Prod.ext z.symm (k.symm.trans z.symm))
        simp [aligned,wavePair,order,p]
      simp [preparedWave,wavePair,k]
    simp
  · intro x _ e
    simp [preparedWave,wavePair,Ne.symm e]
  simp

variable [NeZero m]

theorem actual_peak (n : ℕ) :
    sweep (Pattern.P + Pattern.Q) (step m) (freshSource (Fin m)) (Pattern.response m) (true,true) n = peak m n := by
  have g : sweep (Pattern.P + Pattern.Q) (step m) (freshSource (Fin m)) (Pattern.response m) (true,true) n =
      ‖∑ x, preparedWave m n x * conj (aligned m x)‖^2 := by
    rw [sweep,Detector.output,source,event,← normSq_eq_norm_sq,
      ← ofReal_re (normSq _),← mul_conj]
    simp only [weight,outer,map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
    apply congrArg Complex.re
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [g,amplitude_sum,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,peak]
  rw [div_eq_mul_inv,← inv_pow]
  ring

theorem imposed {H : A → ℝ} {F : B → ℝ} {S : Table (A × B)} {k : ℕ}
    [Fintype A] [Fintype B] [Fintype O]
    (s : State S) (h : Invariant (sumLaw H F) S) (c : costAtMost S k) (lt : k < span m)
    (t : ℝ) (T : Detector (A × B) O) (o : O)
    {ε : ℝ} (e : ∀ n, 0 < n → n < span m+span m → |sweep H t S T o n - peak m n| ≤ ε) :
    1 / ((span m:ℝ) * (m:ℝ)^3) ≤ ε :=
  penalty (recurrence s h c lt t T o)
    (fun _ => (T.valid (turning s _ _)).pos o) e
end Seed
end Decision

end ClockNetwork.Intervene.Visibility
