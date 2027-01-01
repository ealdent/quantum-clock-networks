import TorusChargeCostExcess

/-! # A linear bound for expected absolute stress error -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


theorem surplus_step {x : Space} {M a η B c : ℝ} {g f : AllOcc → ℝ}
    (hu : ‖x‖ = 1) (hc : |c| ≤ M) (ha : 0 < a)
    (hb : ∀ μ, |f μ| ≤ g μ)
    (hm : ∀ E : Finset AllOcc, (∑ μ ∈ E, g μ * ‖x μ‖^2) ≤ B)
    (hl : ∀ E : Finset AllOcc, (∀ μ ∈ E, ¬ |f μ - c| ≤ 2 * (g μ - M) + a) →
      (∑ μ ∈ E, ‖x μ‖^2) ≤ η) :
    L1At f x c (2 * (B - M) + (a + 3*M*η)) := by
  intro E
  have hM := (abs_nonneg _).trans hc
  have ht := ((Occupation.fock_mass x).const_mul (a - 2*M)).const_add (2*B+3*M*η)
  rw [hu,one_pow,mul_one,show 2*B+3*M*η + (a-2*M) = 2*(B-M)+(a+3*M*η) by ring] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop E] with G hg
  refine (Finset.sum_le_sum_of_subset_of_nonneg hg (fun μ _ _ =>
    mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans ?_
  let P := fun μ => ¬ |f μ - c| ≤ 2 * (g μ - M) + a
  have hsum := mul_le_mul_of_nonneg_left
    (hl (G.filter P) fun μ hm => (Finset.mem_filter.mp hm).2) (by positivity : 0 ≤ 3*M)

  refine le_trans ?_ (add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left
    (hm G) (by norm_num : (0:ℝ) ≤ 2)) hsum) (_ : ℝ))
  rw [Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro μ _
  have hpos := (abs_nonneg _).trans (hb μ)
  have hbound : |f μ - c| ≤ 2*g μ + (if P μ then 3*M else 0) + (a-2*M) := by
    split
    · linarith [abs_sub (f μ) c,hb μ]
    rename_i hn
    have hh := not_not.mp (show ¬¬ |f μ - c| ≤ 2 * (g μ - M) + a from hn)
    linarith
  refine (mul_le_mul_of_nonneg_right hbound (sq_nonneg _)).trans_eq ?_
  split <;> ring

def PartialMean (f : AllOcc → ℝ) (x : Space) (B : ℝ) :=
  ∀ E : Finset AllOcc, (∑ μ ∈ E, f μ * ‖x μ‖^2) ≤ B

theorem surplus_transfer (hp : Localized α ψ) {f g : Sample → ℝ} {c M : ℝ}
    (hc : |c| ≤ M) (hb : ∀ x, 0 < x.2.1 → |f x| ≤ g x)
    (hl : ∀ a > 0, ∀ᶠ x in escaping ψ, |f x - c| ≤ 2 * (g x - M) + a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in sections, ∀ B, PartialMean (fun μ => g (y.1,y.2,μ)) (ψ y.2).val B →
      L1At (fun μ => f (y.1,y.2,μ)) (ψ y.2).val c (2 * (B - M) + ε) := by
  let a := ε/2
  let η := a / (3*M + 1)
  have hM := (abs_nonneg _).trans hc
  have ha : 0 < a := half_pos hε
  have hη : 0 < η := by unfold η; positivity
  have hs : a + 3*M*η ≤ ε := by
    have he : η * (3*M + 1) = a := div_mul_cancel₀ _ (by positivity)
    linarith [show a = ε/2 from rfl]
  unfold sections
  rw [eventually_curry_iff]
  filter_upwards [escaping_iff.mp (hl a ha)] with F he
  filter_upwards [eventually_probability.mp he η hη,self_mem_nhdsWithin] with h hh hh' B hm E
  exact (surplus_step (x:=(ψ h).val) (hp.unit h hh') hc ha
    (fun μ => hb (F,h,μ) hh') hm hh E).trans (add_le_add_left hs _)

/-- Every upper bound B on the omitted mean energy controls the absolute
stress error. B may depend on the retained sites and on h. -/
theorem omitted_mean (hp : Localized α ψ) (ha : HasFirst α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in sections, ∀ a b : Option I, ∀ B,
      PartialMean (fun μ => energy (y.1,y.2,μ)) (ψ y.2).val B →
      L1At (fun μ => stress4 (y.1,y.2,μ) a b) (ψ y.2).val (block (-flow α) a b)
        (2 * (B - size (flow α)) + ε) :=
  eventually_all.mpr fun a => eventually_all.mpr fun b =>
    surplus_transfer hp (f:=fun x => stress4 x a b) (target_le α a b) (stress4_energy a b)
      (fun _ h => (excess4 hp ha h).mono fun _ hx => hx a b) hε

/-- With only a limsup bound B on the expected total cost, the same
factor two controls every component in absolute mean. -/
theorem total_mean (hp : Localized α ψ) {B : ℝ} (hb : Within ψ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in sections, ∀ a b : Option I,
      L1At (fun μ => stress4 (y.1,y.2,μ) a b) (ψ y.2).val (block (-flow α) a b)
        (2 * (B - minimum α) + ε) := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  have ha := (within_necessary hp hb).1
  have hl := surplus_transfer hp (f:=fun x => stress4 x a b) (g:=fun x => budget freq x.2)
    (show |block (-flow α) a b| ≤ minimum α from (target_le _ _ _).trans
      (le_add_of_nonneg_left (first_nonneg α))) (stress4_le a b)
    (fun _ h => (excess_total hp ha h).mono fun _ hx => hx a b) (half_pos hε)
  have hu : ∀ᶠ y in sections, MeanBound freq (ψ y.2).val y.2 (B + ε/4) :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ => hb _ (by positivity))
  filter_upwards [hl,hu] with y hy hm
  convert hy _ hm using 1
  ring

#print axioms omitted_mean
#print axioms total_mean

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
