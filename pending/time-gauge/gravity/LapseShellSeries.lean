import LapseShellColumn

/-! # The actual spatial commutator has a summable one-ray budget -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

namespace Face
variable {d : ℕ} {f : Face d}

variable {B : Ω → Volume}

omit [InnerProductSpace ℂ F] in
theorem spatial_series {x : State μ F}
    (hc : ∀ z, Column (m z) (B z))
    (hv : Integrable (fun z => (v z).bound ^ 2 * ρ x z) μ)
    (hb : Integrable (fun z => (B z).bound ^ 2 * ρ x z) μ)
    (i j : ℕ → ℕ) (hi : Function.Injective i) (hj : Function.Injective j)
    (h₁ : ∀ n, i n ≤ n+1) (h₂ : ∀ n, j n ≤ n+1) :
    Summable (fun n => |line.spatial v m x 0 (si (i n)) (co (j n))| / ((n:ℝ)+1)) := by
  let g (n : ℕ) z := line.skew (v z) (m z) 0 (si (i n)) (co (j n)) * ρ x z / ((n:ℝ)+1)
  have hG : Summable (fun n => |∫ z, g n z ∂μ|) := by
    apply dominated ((hv.add hb).const_mul 4)
    intro z T
    have hn : 0 ≤ ρ x z := sq_nonneg _
    have ht (n : ℕ) : |g n z| ≤
        (E (v z) (i n) + E (v z) (j n) + E (B z) (i n) + E (B z) (j n)) * ρ x z := by
      unfold g
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)+1),abs_mul,abs_of_nonneg hn,mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (ray_bound (v z) (hc z) (h₁ n) (h₂ n)) hn
    refine (Finset.sum_le_sum fun n _ => ht n).trans ?_
    simp only [←Finset.sum_mul,Finset.sum_add_distrib,Pi.add_apply,←add_mul,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn
    linarith only [total (v z) hi T,total (v z) hj T,total (B z) hi T,total (B z) hj T]
  apply hG.congr
  intro n
  unfold g spatial
  rw [integral_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)+1)]

omit [InnerProductSpace ℂ F] in
theorem skew_series {x : State μ F} (hc : ∀ z, Column (m z) (B z))
    (hv : Integrable (fun z => (v z).bound ^ 2 * ρ x z) μ)
    (hb : Integrable (fun z => (B z).bound ^ 2 * ρ x z) μ)
    (β : ℝ) (i j : ℕ → ℕ) (hi : Function.Injective i) (hj : Function.Injective j)
    (h₁ : ∀ n, i n ≤ n+1) (h₂ : ∀ n, j n ≤ n+1) :
    Summable (fun n => β * line.spatial v m x 0 (si (i n)) (co (j n)) / ((n:ℝ)+1)) := by
  have h := spatial_series hc hv hb i j hi hj h₁ h₂
  have hs : Summable (fun n => line.spatial v m x 0 (si (i n)) (co (j n)) / ((n:ℝ)+1)) :=
    Summable.of_norm (h.congr (fun n => by
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)+1)]))
  simpa only [mul_div_assoc] using hs.mul_left β

theorem bracket_series (hc : ∀ z, Column (m z) (B z))
    (hv : Integrable (fun z => (v z).bound ^ 2 * ρ u.ψ.val z) μ)
    (hb : Integrable (fun z => (B z).bound ^ 2 * ρ u.ψ.val z) μ)
    {β : ℝ} (hh : line.Bracket u v m β) :
    Summable (fun n => |line.pulses.combined u (ray n) 0| / ((n:ℝ)+1)) := by
  have h := skew_series hc hv hb β
  have hi : Function.Injective (fun n : ℕ => n+1) := fun _ _ => Nat.succ.inj
  have he := (((h id id Function.injective_id Function.injective_id
    (fun _ => Nat.le_succ _) (fun _ => Nat.le_succ _)).add
    (h id _ Function.injective_id hi (fun _ => Nat.le_succ _) (fun _ => le_rfl))).add
    (h _ id hi Function.injective_id (fun _ => le_rfl) (fun _ => Nat.le_succ _))).add
    (h _ _ hi hi (fun _ => le_rfl) (fun _ => le_rfl))
  apply he.norm.congr
  intro n
  unfold Bracket at hh
  simp only [Cayley.combined,ray_step,hh,Real.norm_eq_abs,id_eq,←add_div,abs_div,
    abs_of_pos (show (0:ℝ)<(n:ℝ)+1 by positivity)]
  rfl

end Face
end Torus
#print axioms Torus.Face.spatial_series
#print axioms Torus.Face.bracket_series
end ADM.LapseShell
