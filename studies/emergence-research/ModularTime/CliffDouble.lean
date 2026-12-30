import ModularTime.CliffClock
import ModularTime.CliffReal

noncomputable section
namespace ModularTime.Clifford.Cosine
open Real Set Submodule
open scoped InnerProductSpace
variable {K : Type*} [Fintype K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ω a : K → ℝ} {R U : ℝ → Op H} {g : H}

/-- No occupied-line condition is needed for the longer test. In fact
the candidate law supplies the whole rank certificate and the device
can use arbitrary reflections labeled by real numbers. -/
theorem unrestricted (b : ∀ t, Bit (R t)) (unit : ‖g‖=1)
    (ω a : K → ℝ) {n : ℕ} (size : 2*Fintype.card K ≤ n+2)
    (ok : ∀ l, List.length l ≤ n+3 → ‖branch (choose R) g l‖^2 = record (data ω a) l)
    (l : List Label) : ‖branch (choose R) g l‖^2 = record (data ω a) l := by
  have sym : ∀ i j, data ω a i j=data ω a j i := by
    intro i j
    rw [← read,← read,real_inner_comm]
  have opp : ∀ i, ∃ j, choose R j= -choose R i ∧ ∀ t, data ω a j t= -data ω a i t := by
    intro i
    obtain ⟨j,h,d⟩ := other R ω a i
    exact ⟨j,h,fun t => by rw [← read,← read,d,inner_neg_left]⟩
  have q : Module.finrank ℝ (Space K) ≤ n+2 := by
    simpa [Space,Fintype.card_prod,mul_comm] using size
  exact from_predictions (reflection b) unit sym opp (vec ω a) (fun i j => (read _ _ _ _).symm)
    q ok l

end ModularTime.Clifford.Cosine

