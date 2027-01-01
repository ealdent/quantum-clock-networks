import SplitLocalFourWord

/-! # Uniform control of ordered products of four local Wick blocks -/
noncomputable section
namespace ADM.Split.LocalFour
open SplitLimit SplitWick SplitADM Cost Finset
open Cloud (S Word ordered)
open Grid (gram)
open Wave.Cube (Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {κ : Type} [DecidableEq κ] {j d : ℕ}


variable (P : Site (W.index j) → Chart (W.index j) κ)

theorem blocks_isolated
    (hp : ∀ x, (P x).On (fun l => l ≠ []))
    (hs : ∀ x, (P x).On (localWords x))
    {x y z w : Site (W.index j)} (hi : Moment.Isolated x y z w) :
    gram 1 (((P x).wick (S j κ) * (P y).wick (S j κ) *
      (P z).wick (S j κ) * (P w).wick (S j κ)) 1) = 0 := by
  have h (u) : (P u).On (fun l => l ≠ [] ∧ localWords u l) :=
    fun i hx he => ⟨hp u i hx he, hs u i hx he⟩
  have ht := Moment.four_bound (S j κ) (Cloud.test 1 1)
    (h x) (h y) (h z) (h w) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) 0
    (fun _ _ _ _ hl hm hr hs => by
      rw [Cloud.test_apply, words_isolated hl hm hr hs hi, norm_zero]; simp)
  simpa only [Cloud.test_apply, zero_mul, norm_le_zero_iff] using ht

theorem blocks_bound {B : ℝ} (hm : ∀ x, mass (P x) ≤ B)
    (hd : ∀ x, (P x).On (fun l => l.length ≤ d))
    (x y z w : Site (W.index j)) :
    ‖gram 1 (((P x).wick (S j κ) * (P y).wick (S j κ) *
      (P z).wick (S j κ) * (P w).wick (S j κ)) 1)‖ ≤ Cloud.cost (4*d) 4 * B^4 := by
  have ht := Moment.four_bound (S j κ) (Cloud.test 1 1)
    (hd x) (hd y) (hd z) (hd w) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (Cloud.cost (4*d) 4) (fun l m r s hl hm hr hs => by
      simpa only [Cloud.test_apply, Cloud.ordered_cons, Cloud.ordered_nil, mul_one, mul_assoc] using
        ordered_vac_bound [l,m,r,s] (show [l,m,r,s].length ≤ 4 from le_rfl)
          (d := d) (by simp [hl, hm, hr, hs]))
  simp only [Moment.weighted_one, Cloud.test_apply] at ht
  have hc := Cloud.cost_pos (4*d) 4
  have hn (u) := mass_nonneg (P u)
  have hb := (hn x).trans (hm x)
  refine ht.trans ?_
  rw [show Cloud.cost (4*d) 4 * B^4 = Cloud.cost (4*d) 4 * B * B * B * B by ring]
  gcongr <;> first | exact hm _ | exact hn _

theorem controlled {B : ℝ} (hm : ∀ x, mass (P x) ≤ B)
    (hp : ∀ x, (P x).On (fun l => l ≠ []))
    (hd : ∀ x, (P x).On (fun l => l.length ≤ d))
    (hs : ∀ x, (P x).On (localWords x)) :
    Moment.Four.Controlled (fun x y z w => gram 1 (((P x).wick (S j κ) * (P y).wick (S j κ) *
      (P z).wick (S j κ) * (P w).wick (S j κ)) 1)) (Cloud.cost (4*d) 4 * B^4) := by
  intro x y z w
  refine ⟨blocks_bound P hm hd x y z w, fun hi => ?_⟩
  dsimp only
  rw [blocks_isolated P hp hs hi, norm_zero]
  have hc := Cloud.cost_pos (4*d) 4
  positivity

#print axioms blocks_isolated
#print axioms blocks_bound
#print axioms controlled

end ADM.Split.LocalFour
