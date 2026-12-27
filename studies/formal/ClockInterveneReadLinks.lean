import Formal.ClockInterveneFourValues
import Formal.ClockInterveneUniform

/-! Back to the two qubit clocks. A two-bit record at each link
forces equality of the two agreement rates even if the carrier has
arbitrarily many levels. Coarse tags need not silence other detectors. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

variable {A X Y F B D : Type}
variable [Fintype X] [Fintype Y] [Fintype D] [Fintype F]

/-- Every output entry crossing the selected clock energy separation
vanishes. The machine may use every leftover part of both links. -/
theorem missing_entry {H : A → ℝ} {E : X → ℝ} {G : Y → ℝ}
    {ρ : Table (A × X × Y)} (p : Invariant (sumLaw H (sumLaw E G)) ρ)
    (τ : Table F) (V : Send ((X × Y) × F) B D) {δ : ℝ} (d : δ ≠ 0)
    (x y : A × B) (h : H y.1 = H x.1 + δ) :
    emit (load (sealed (bands E G δ) ρ) τ) V x y = 0 := by
  unfold emit
  refine sum_eq_zero fun m _ => sum_eq_zero fun n _ => ?_
  by_cases e : sumLaw H (sumLaw E G) (x.1,m.1) =
      sumLaw H (sumLaw E G) (y.1,n.1)
  · have k : sumLaw E G m.1 = sumLaw E G n.1 + δ := by
      change H x.1 + sumLaw E G m.1 = H y.1 + sumLaw E G n.1 at e
      linarith
    simp [load,sealed,different_bands E G d k]
  simp [load,sealed,p _ _ e]

/-- After both private writes, the answer table cannot display the
quarter-turn gap. This refers to the fixed local comparator. -/
theorem monitored {E : X → ℝ} {G : Y → ℝ}
    {ρ : Table (Pair × X × Y)} (s : State ρ)
    (p : Invariant (sumLaw energy (sumLaw E G)) ρ)
    {τ : Table F} (u : State τ) {V : Send ((X × Y) × F) Pair D} (v : Isometry V) :
    let σ := emit (load (sealed (bands E G 2) ρ) τ) V
    gap σ rate = 0 ∧ gain σ = 1/2 ∧
    (∀ ε, (∀ a b, radius target σ a b ≤ ε) → 1/4 ≤ ε) ∧ 1/8 ≤ average target σ := by
  intro σ
  have a : State σ := emit_state (load_state (sealed_state _ s) u) v
  have z : signal σ low = 0 :=
    missing_entry p τ V (by norm_num : (2 : ℝ) ≠ 0) (slot low) (slot (flip low))
      (by norm_num [slot,PairTest.flip,low,energy,sumLaw,charge])
  have k : gap σ rate = 0 := by rw [main_gap a,z,zero_re,mul_zero]
  have eq := sub_eq_zero.mp k
  refine ⟨k,by rw [gain_eq,k]; ring,?_⟩
  have m (i j : Bool) := event_to_table target σ target_optimal.1 a i j
  have l := m false false
  have r := m true true
  rw [target_table] at l r
  norm_num only [if_true,if_false,Bool.false_eq_true] at l r
  constructor
  · exact fun _ fit => diagonal_floor eq (l.trans (fit _ _)) (r.trans (fit _ _))
  simp only [average,Fintype.sum_bool]
  linarith [(abs_le.mp l).2,(abs_le.mp r).1,(abs_nonneg _).trans (m false true),
    (abs_nonneg _).trans (m true false)]

omit [Fintype F] in
/-- With any independently prepared register state the actual target
has the same table whether or not either site writes a record. -/
theorem target_indifferent {μ : Table (X × Y)} (s : State μ)
    (V : Send (X × Y) Pair D) (E : X → ℝ) (G : Y → ℝ) (i j : Bool) :
    emit (load (sealed (switches (band 2 ∘ E) (band 2 ∘ G) i j)
      (tensor (pairDM false false) μ)) (payload (pairDM false false))) (device V) = target :=
  bypass (pair_state _ _) s _ _ _

omit [Fintype F] in
theorem floor_attained {μ : Table (X × Y)} (s : State μ)
    {E : X → ℝ} {G : Y → ℝ} (a : Invariant (sumLaw E G) μ)
    (V : Send (X × Y) Pair D) :
    Invariant (sumLaw energy (sumLaw (sumLaw E G) (freshEnergy energy)))
      (load (tensor uniformPair μ) (payload uniformPair)) ∧
    emit (load (sealed (bands E G 2) (tensor uniformPair μ)) (payload uniformPair))
      (device V) = blank := by
  refine ⟨(load_stationary (tensor_state uniform_ok s) (payload_valid uniform_ok)).mpr
    ⟨tensor_fixed uniform_fixed a,?_⟩,bypass uniform_ok s _ _ _⟩
  rintro (_|x) (_|y) e <;> try rfl
  exact uniform_fixed x y e

namespace Rungs
/-- Scale the ten energies to either qubit gap. The two links may
use different ternary encodings. -/
def rescale (h : Bool → ℝ) (j : Fin 10) :=
  (required h true - required h false) * ladder j / 6

theorem three_any_gap {h : Bool → ℝ} (e : Function.Injective h) (f g : Label) :
    CanPass h (sumLaw (rescale h) (rescale h)) (paired f g) := by
  rw [record_iff e]
  obtain ⟨a,b,c,d,v,p,q⟩ := trits f g
  refine ⟨required h false + (rescale h a + rescale h b),(f a,g b),?_⟩
  intro i
  cases i
  · exact ⟨(a,b),rfl,rfl⟩
  refine ⟨(c,d),?_,by simp [paired,p,q]⟩
  have z : ladder a + ladder b = ladder c + ladder d + 6 := by
    unfold ladder
    exact_mod_cast v
  simp only [sumLaw,rescale]
  linear_combination -(required h true - required h false)/6 * z
end Rungs

end ClockNetwork.Intervene.Carrier
