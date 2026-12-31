import GraphKinematicsSpeed

/-! # Countably many ambient charts yield an exact Hamiltonian on the observed space -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem pass {f : ℕ → ℂ} {g h : ℕ → ℝ} {a : ℂ} {b : ℝ}
    (hf : HasSum f a) (hg : Summable (fun n => g n ^ 2))
    (hb : 0 ≤ b) (hh : HasSum (fun n => h n ^ 2) (b^2))
    (hl : ∀ n, ‖f n‖ ≤ g n * h n) :
    ‖a‖ ≤ Real.sqrt (∑' n, g n ^ 2) * b := by
  apply le_of_tendsto hf.norm
  refine Eventually.of_forall fun I => ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hl n).trans ?_)
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq I g h
  have h₂ := hg.sum_le_tsum I (fun n _ => sq_nonneg _)
  have h₃ : ∑ n ∈ I, h n ^ 2 ≤ b^2 := by
    rw [←hh.tsum_eq]
    exact hh.summable.sum_le_tsum I (fun n _ => sq_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  exact h₁.trans (mul_le_mul h₂ h₃ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (tsum_nonneg fun _ => sq_nonneg _))

namespace Positions
variable (s : Positions D E) (q : Tensor D) (W : s.Potential)

/-- The start vectors include the square roots of the mixture weights.
No orthogonality of chart images in the observed space is required. -/
def Mixture (c : ℕ → Chart D F) : Prop :=
  ∀ a, HasSum (fun n => (c n).avg a) (s.mean a)

theorem mass {c : ℕ → Chart D F} (hm : s.Mixture c) (b : D) :
    HasSum (fun n => ‖(c n).read b (c n).start‖^2) (‖s.J b‖^2) := by
  have k := Complex.hasSum_re (hm (star b*b))
  have he {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (v : Y) :
      (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) v
  simp only [Chart.pair,←s.pair,he] at k
  exact k

theorem score {c : ℕ → Chart D F} {a : D} (hm : s.Mixture c)
    (p : ∀ n, (c n).Speed q a)
    (hp : ∀ w, Summable (fun n => (p n).cost w ^ 2)) :
    s.Score q a := by
  intro w
  refine ⟨Real.sqrt (∑' n, (p n).cost w ^ 2),Real.sqrt_nonneg _,fun b => ?_⟩
  exact pass (hm (w*q.G a b)) (hp w) (norm_nonneg _) (s.mass hm b)
    (fun n => (p n).weighted w b)

/-- Input is chartwise square-root transport with finite, square-summable
speeds for local generators. Output includes the *vector* product identity
for the mixed kinetic contact, on the entire common algebra. -/
theorem of_mixture [CompleteSpace E] {c : ℕ → Chart D F} {S : Set D}
    (hm : s.Mixture c) (hs : Algebra.adjoin ℂ S = ⊤)
    (p : ∀ a ∈ S, ∀ n, (c n).Speed q a)
    (hp : ∀ a ha w, Summable (fun n => (p a ha n).cost w ^ 2)) :
    ∃ H : s.Operator, s.Develops q W H ∧
      ∀ r l b : D, ∃ x y z : E, s.Product r (H (s.insertion (l*b))) x ∧
        s.Product l (H (s.insertion (r*b))) y ∧
        s.Product (r*l) (H (s.insertion b)) z ∧
        H (s.insertion (r*(l*b))) - x - y + z = (-2:ℂ) • s.J (q.G r l*b) := by
  have ht (a : D) (ha : a ∈ S) : s.Score q a := s.score q hm (p a ha) (hp a ha)
  obtain ⟨H,hH,_⟩ := s.construct q W hs ht
  exact ⟨H,hH,s.all_products q W hs ht hH⟩

end Positions
#print axioms Positions.mass
#print axioms Positions.score
#print axioms Positions.of_mixture
end ADM.GraphKinematics
