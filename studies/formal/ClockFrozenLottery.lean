import Formal.ClockFrozenResult

/-!
Use one unknown real origin against the entire finite
lottery. The averaging times depend only on the common
generator, so the individual delays and known shifts
of the baseline may depend on the ticket.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Frozen
open Readout Resonance Register Offset Apparatus Grouped

open Epoch BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}
open scoped ComplexOrder
variable {T : Operator Z} {D : Z → Prop} {v : Mat (Z × Z)}

def rate (w : J → ℝ) (F : Z → ℝ) (h : State ρ) (s : J → ℝ) :=
  ∑ j, w j * result F h (s j)
def score (w : J → ℝ) (U : J → Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z)
    (v s : J → ℝ) (t : ℝ) :=
  ∑ j, w j * ExchangeRead.fair (U j) F ρ (v j+t) (s j)

variable {w : J → ℝ} {U : J → Operator (Z × Z)}

theorem average_bound (h : State ρ) (F : Z → ℝ) (s v : ℝ) (g : Effect M) :
    let z := dates (gather F)
    let N := Fintype.card (Coins ((Z × Z) × Z × Z))
    ∑ k, ExchangeRead.fair M F ρ (v + z k) s ≤ (N:ℝ) * result F h s := by
  have b := (BinarySign.optimal (Epoch.herm (gather F) (symmetric_delta F h s))).2.2 M g
  let L := gather F
  let A := delta F ρ s
  have q := finite_average L (shifted L A v) M
  rw [Epoch.erase,Subsingleton.elim (fun a b : Z × Z => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq (Z × Z))] at q
  unfold L A at q
  simp only [value_diff,← Epoch.compose (gather F) (delta F ρ s) v,← sum_div,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one,result]
  change _ ≤ _ * ((1 + BinarySign.positive (Epoch.herm L (symmetric_delta F h s))) / 2)
  rw [q]
  unfold L
  linarith only [mul_le_mul_of_nonneg_left b
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Coins ((Z × Z) × Z × Z))))]

theorem attains (h : State ρ) (w : J → ℝ) (F : Z → ℝ) (s u : J → ℝ) (t : ℝ) (f : Bool) :
    ExchangeRead.chance w (fun j => detector F h (s j)) F ρ (fun j => u j+t) s f = rate w F h s := by
  simp only [ExchangeRead.chance,rate,wins]

theorem lottery (h : State ρ) (F : Z → ℝ) (s v : J → ℝ) (c : ℝ)
    (g : ∀ j, Effect (U j)) (r : ∀ j, 0 ≤ w j) :
    ∃ t ≥ c, score w U F ρ v s t ≤ rate w F h s ∧
      ∃ f, ExchangeRead.chance w U F ρ (fun j => v j+t) s f ≤ rate w F h s := by
  let z := dates (gather F)
  let d := c + ∑ k, |z k|
  let N := Fintype.card (Coins ((Z × Z) × Z × Z))
  have b : ∑ k, score w U F ρ v s (d+z k) ≤ (N:ℝ) * rate w F h s := by
    unfold score rate
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j _
    simp only [← add_assoc,← mul_sum]
    rw [mul_left_comm (N:ℝ) (w j)]
    exact mul_le_mul_of_nonneg_left (average_bound h F (s j) (v j+d) (g j)) (r j)
  obtain ⟨k,e⟩ := some_le (g:=fun k => score w U F ρ v s (d+z k)) b
  have a : c ≤ d + z k := by
    have p : |z k| ≤ ∑ i, |z i| := single_le_sum (f:=fun i => |z i|)
      (fun _ _ => abs_nonneg _) (mem_univ k)
    unfold d;linarith [neg_le_abs (z k)]
  refine ⟨d + z k,a,e,?_⟩
  by_contra! p
  simp only [score,ExchangeRead.fair,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib] at e
  unfold ExchangeRead.chance at p
  linarith only [e,p true,p false]

theorem finite_loss (h : State ρ) (F : Z → ℝ) :
    ∃ δ > (0:ℝ), ∀ (J : Type) [Fintype J] (w : J → ℝ) (U : J → Operator (Z × Z)),
      (∀ j, Effect (U j)) → (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      ∀ s v c, ∃ t ≥ c, score w U F ρ v s t ≤ 1-δ ∧
        ∃ f, ExchangeRead.chance w U F ρ (fun j => v j+t) s f ≤ 1-δ := by
  obtain ⟨δ,q,b⟩ := floor h (H:=fun _ => 0) (fun _ _ _ => rfl) F
  refine ⟨δ,q,fun J _ w U g r n s v c => ?_⟩
  have p : rate w F h s ≤ 1-δ := by
    calc
      _ ≤ ∑ j, w j * (1-δ) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b _) (r i)
      _ = _ := by rw [← sum_mul,n,one_mul]
  obtain ⟨t,k,u,f,e⟩ := lottery h F s v c g r
  exact ⟨t,k,u.trans p,f,e.trans p⟩

end ClockNetwork.Frozen
