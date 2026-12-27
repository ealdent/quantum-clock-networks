import Formal.ClockFlux

/-!
Exponential suppression of simultaneous occupancy. The chosen set can
be the full graph, any one path, or just a set of specified regions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] [Fintype B]

theorem lit_step (f : Policy G B) (S : Finset V) {a : ℝ} (na : 0 ≤ a)
    (lower : S.card * a ≤ price G S) :
    S.card * (1+a^2) * chance f (lit S) ≤
      ∑ i ∈ S, chance f (lit (S.erase i)) := by
  have av := sum_le_sum (s := S) fun i hi => lit_flux f hi a
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at av
  have e := price_event f (lit_local S)
  have m := (mul_le_mul_of_nonneg_right lower (chance_nn f (lit S))).trans e
  linarith [mul_le_mul_of_nonneg_left m na]

theorem lit_exp (f : Policy G B) (S : Finset V) {a : ℝ} (na : 0 ≤ a)
    (lower : ∀ i ∈ S, a ≤ gain (hood G i).card) :
    (1+a^2)^S.card * chance f (lit S) ≤ 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · have low : S.card * a ≤ price G S := by
        simpa only [price,sum_const,nsmul_eq_mul] using sum_le_sum lower
      have bound := lit_step f S na low
      have pred : (1+a^2)^(S.card-1) * (∑ i ∈ S, chance f (lit (S.erase i))) ≤ S.card := by
        rw [mul_sum]
        calc
          _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
            refine sum_le_sum fun i k => ?_
            rw [← card_erase_of_mem k]
            exact ih (S.erase i) (erase_ssubset k) (fun j hj => lower j (mem_of_mem_erase hj))
          _ = _ := by simp
      have le := (mul_le_mul_of_nonneg_left bound
        (show 0 ≤ (1+a^2)^(S.card-1) by positivity)).trans pred
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by exact_mod_cast card_pos.mpr h)
      rw [mul_one,show (1+a^2)^S.card = (1+a^2)^(S.card-1) * (1+a^2) by
        rw [← pow_succ,Nat.sub_add_cancel (card_pos.mpr h)]]
      linarith
    rw [not_nonempty_iff_eq_empty.mp h]
    have full : lit (∅ : Finset V) = (fun _ : Word G B => True) := by
      funext x; simp [lit]
    simp [full,chance_all]

theorem simultaneous (f : Policy G B) (S : Finset V) (d : ℕ)
    (deg : ∀ i ∈ S, (hood G i).card ≤ d) :
    chance f (lit S) ≤ (1 / (1+(1/((d:ℝ)+1))^2))^S.card := by
  have l := lit_exp f S (a := 1/((d:ℝ)+1)) (by positivity) (fun i h => gain_ge (deg i h))
  rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
  exact l

end ClockNetwork
