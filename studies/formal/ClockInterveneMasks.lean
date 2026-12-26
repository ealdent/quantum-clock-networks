import Formal.ClockInterveneEcho

/-! The first settings are independently chosen. Fix the fresh readings
at (off, off). A hidden random subset of sites keeps a record, drawn
independently of the input and the questions. It may have correlations
between sites. There is a simple exact inverse on the nonzero contrast. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Finset

abbrev Sheet := Pair → ℝ

structure MaskLaw (w : Sheet) : Prop where
  pos : ∀ m, 0 ≤ w m
  norm : w low + w up + w down + w high = 1

def readings (ρ : Table Box) (w : Sheet) (f : Pair → Pair) (x : Pair) :=
  ∑ m, w m * echoRate ρ x low m (f m)

def signalLeft (b : ℝ) (w : Sheet) : Sheet
  | (false,false) => b
  | (false,true) => 1/2 + (b-1/2) * (w low + w down)
  | (true,false) => 1/2 + (b-1/2) * (w low + w up)
  | (true,true) => 1/2 + (b-1/2) * w low

theorem masks_formula {ρ : Table Box} (s : State ρ) {w : Sheet} (d : MaskLaw w)
    (f : Pair → Pair) : readings ρ w f = signalLeft (rates ρ false false) w := by
  have n := d.norm
  unfold low up down high at n
  funext ⟨a,b⟩
  rw [readings,Fintype.sum_prod_type]
  cases a <;> cases b <;>
    simp [echo_law s,breaks,low,up,down,signalLeft]
  · linear_combination (rates ρ false false) * n
  all_goals linear_combination n / 2

def infer (p : Sheet) : Sheet
  | (false,false) => (p high-1/2) / (p low-1/2)
  | (false,true) => (p down-p high) / (p low-1/2)
  | (true,false) => (p up-p high) / (p low-1/2)
  | (true,true) => (p low-p down-p up+p high) / (p low-1/2)

theorem recover_law {b : ℝ} (k : b ≠ 1/2) {w : Sheet} (d : MaskLaw w) :
    infer (signalLeft b w) = w := by
  have h := sub_ne_zero.mpr k
  have n := d.norm
  unfold low up down high at n
  funext ⟨a,c⟩
  cases a <;> cases c <;> simp only [infer,low,down,up,signalLeft]
  all_goals apply (div_eq_iff h).mpr
  all_goals first | ring1 | linear_combination -(b-1/2) * n

theorem reconstruct {p : Sheet} (k : p low ≠ 1/2) :
    signalLeft (p low) (infer p) = p := by
  have h := sub_ne_zero.mpr k
  funext ⟨a,c⟩
  cases a <;> cases c <;> simp only [signalLeft,infer,low,high,down,up]
  all_goals unfold low at h
  all_goals simp only [← add_div,mul_div_cancel₀ _ h]
  all_goals ring

/-- Exact feasibility test for the specified state, with unknown mask
law. In the zero-contrast case all mask laws give the same data. -/
theorem readings_iff {ρ : Table Box} (s : State ρ) (f : Pair → Pair) (p : Sheet)
    (k : p low ≠ 1/2) :
    (∃ w, MaskLaw w ∧ readings ρ w f = p) ↔
      p low = rates ρ false false ∧ MaskLaw (infer p) := by
  constructor
  · rintro ⟨w,d,rfl⟩
    rw [masks_formula s d] at k ⊢
    exact ⟨rfl,(recover_law k d).symm ▸ d⟩
  rintro ⟨e,d⟩
  exact ⟨infer p,d,by rw [masks_formula s d,← e,reconstruct k]⟩

theorem no_contrast {ρ : Table Box} (s : State ρ) {w : Sheet} (d : MaskLaw w)
    (f : Pair → Pair) (h : rates ρ false false = 1/2) :
    readings ρ w f = fun _ => 1/2 := by
  rw [masks_formula s d,h]
  funext ⟨a,b⟩
  cases a <;> cases b <;> simp [signalLeft]

theorem target_return {w : Sheet} (d : MaskLaw w) (f : Pair → Pair) :
    readings target w f = signalLeft (3/4) w ∧ readings shadow w f = signalLeft (3/4) w := by
  rw [masks_formula target_optimal.1 d,masks_formula shadow_model.1 d,shadow,rates,rates,
    same_rate,target_table]
  norm_num

end ClockNetwork.Intervene.PairTest
