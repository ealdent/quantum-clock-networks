import Formal.ClockReservoirDilution

/-!
Use the diagonal of the complementary effect to
cancel the bias left by partial dephasing. The
correction is positive on every energy basis vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Monitor
variable (M : Operator I)
def complement := paint (fun i => 1 - mean M (Meter.ket i))
omit [DecidableEq I] in
theorem ket_weight (i : I) : weight (Meter.ket i) = 1 := by
  rw [weight,sum_eq_single i]
  · simp [Meter.ket]
  · intro j _ e
    simp [Meter.ket,Ne.symm e]
  simp

theorem diagonal_at (i : I) :
    mean (complement M) (Meter.ket i) = 1 - mean M (Meter.ket i) := by
  rw [complement,paint_mean]
  simp [Meter.ket]

omit [DecidableEq I] in
theorem backup (x : I → ℂ) :
    mean (complement M) x = weight x - diagMean M x := by
  rw [complement,paint_mean,weight,diagMean,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem backup_exact (x : I → ℂ) :
    diagMean (complement M) x = weight x - diagMean M x := by
  rw [diagMean,weight,diagMean,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [diagonal_at]; ring

omit [DecidableEq I] in
theorem positive_backup (g : Effect M) : Effect (complement M) := by
  apply paint_effect
  intro i
  have a := g.upper (Meter.ket i)
  rw [ket_weight] at a
  exact ⟨sub_nonneg.mpr a,sub_le_self _ (g.lower _)⟩

variable {m : ℕ} [NeZero m] (Q : ZMod m → Operator I) (p : POVM Q)
omit [DecidableEq I] in
include p in
theorem total_backup :
    ∑ k, complement (Q k) = (((m:ℝ)-1:ℝ):ℂ) • (1:Operator I) := by
  apply LinearMap.ext
  intro u
  funext i
  have a : ∑ k, mean (Q k) (Meter.ket i) = 1 := by
    rw [← mean_sum,p.2,mean,Module.End.one_apply,dot_self,ket_weight,Complex.ofReal_one,
      Complex.one_re]
  simp only [LinearMap.sum_apply,sum_apply,complement,paint_at,← sum_mul,
    ← Complex.ofReal_sum,sum_sub_distrib,a,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_one,LinearMap.smul_apply,Pi.smul_apply,Module.End.one_apply,smul_eq_mul]

end ClockNetwork.Reservoir
