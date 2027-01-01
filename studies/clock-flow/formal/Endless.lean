import ClockFlow.HalfGap

/-! Every finite prefix of a programmed process occurs in a
normalizable zero mode. Adjacent gates may all be different. -/
noncomputable section
namespace ClockFlow.HalfLine
open Prediction Real Finset Filter Topology Sustained
variable {a q : ℝ}

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (U : ℕ → Y ≃ₗᵢ[ℝ] Y)

def walk (u : Y) : ℕ → Y
  | 0 => u
  | n+1 => U n (walk u n)

def history (a q : ℝ) (u : Y) (n : ℕ) := √(mass a q n) • walk U u n

def link (a q : ℝ) (n : ℕ) (r : ℝ) (x y : Y) :=
  √(left a q n) • U n x - √r • y

theorem preserved (u : Y) (n : ℕ) : ‖walk U u n‖ = ‖u‖ := by
  induction n with
  | zero => rfl
  | succ n h => rw [walk,LinearIsometryEquiv.norm_map,h]

namespace Rates
variable (h : Rates a q)
include h

theorem solve (u : Y) (n : ℕ) {r b : ℝ} (z : 0 ≤ r)
    (e : HalfLine.left a q n * mass a q n = r*b) :
    link U a q n r (history U a q u n) (√b • walk U u (n+1)) = 0 := by
  rw [link,history,walk,map_smul,smul_smul,smul_smul,← sqrt_mul (h.left_pos _).le,
    ← sqrt_mul z,e,sub_self]

theorem station (u : Y) (n : ℕ) :
    link U a q n (HalfLine.right a q n) (history U a q u n) (history U a q u (n+1)) = 0 :=
  h.solve U _ _ (h.right_pos n).le (h.flux n)

theorem compressed_end (u : Y) (n : ℕ) :
    link U a q n (cap a q n) (history U a q u n) (√(tail a q n) • walk U u (n+1)) = 0 :=
  h.solve U _ _ (h.cap_pos n).le (h.end_flux n)

theorem unique {x : ℕ → Y}
    (ok : ∀ n, link U a q n (HalfLine.right a q n) (x n) (x (n+1)) = 0) :
    ∃! u, x = history U a q u := by
  have s := (sqrt_pos.mpr h.left).ne'
  refine ⟨(√a)⁻¹ • x 0,?_,?_⟩
  · funext n
    induction n with
    | zero => rw [history,mass,walk,smul_inv_smul₀ s]
    | succ n ih =>
      have b := ok n
      rw [link,ih,sub_eq_zero] at b
      have c := h.station U ((√a)⁻¹ • x 0) n
      rw [link,sub_eq_zero] at c
      exact smul_right_injective Y (sqrt_pos.mpr (h.right_pos n)).ne' (b.symm.trans c)
  intro u e
  rw [e,history,mass,walk,inv_smul_smul₀ s]

theorem size (u : Y) (n : ℕ) : ‖history U a q u n‖^2 = mass a q n * ‖u‖^2 := by
  rw [history,norm_weight (h.nonzero _).le,preserved]

theorem normalized (u : Y) : HasSum (fun n => ‖history U a q u n‖^2) (‖u‖^2) := by
  simpa only [h.size U,one_mul] using h.infinite.mul_right (‖u‖^2)

theorem finite_norm (u : Y) (n : ℕ) :
    norm2 (history U a q u) n+‖√(tail a q n) • walk U u (n+1)‖^2 = ‖u‖^2 := by
  rw [norm_weight (h.tail_positive n).le,preserved,norm2]
  simp_rw [h.size U]
  rw [← sum_mul,h.before]
  ring

end Rates
end ClockFlow.HalfLine
