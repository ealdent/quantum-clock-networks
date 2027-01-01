import Hush

/- **The universe with waves that have no limit on their energy.** Waves come in for ever, at most ν s² of them up to the size s. Between two
   arrivals the constraint is a linear equation whose operators may have no bound. -/
namespace Realm
open Complex Set Fields Budget Hush

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The waves and the matter. Wave i comes in at the size S i. K i is its energy without the mean, W i the same energy with another zero point, K' i and W' i are the
    rates of change, and p σ i is its quiet state in the part σ. V n are the regular curves of states between arrival n and arrival n + 1. -/
structure World (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  k : ℝ
  r : ℝ
  ν : ℝ
  e : ℝ
  c : ℝ
  h : ℝ
  H : Op E
  S : ℕ → ℝ
  K : ℕ → ℝ → Op E
  K' : ℕ → ℝ → Op E
  W : ℕ → ℝ → Op E
  W' : ℕ → ℝ → Op E
  p : Bool → ℕ → ℝ → Op E
  V : ℕ → Submodule ℂ (ℝ → E)

namespace World
variable (U : World E)

/-- The bound for the energy of wave i in its quiet state. -/
noncomputable def ε (i : ℕ) (s : ℝ) : ℝ := U.e * U.S i ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)
def κ (s : ℝ) : ℝ := U.k * s
noncomputable def b (s : ℝ) : ℝ := 1 / (U.k * s) ^ 2
noncomputable def b' (s : ℝ) : ℝ := -(2 / s) * U.b s
def D (n : ℕ) : Set ℝ := Icc (U.S n) (U.S (n + 1))
/-- The energy of all waves that have come in, and of the matter, relative to the background. -/
noncomputable def T (n : ℕ) (s : ℝ) : Op E := ∑ i ∈ Finset.range (n + 1), U.K i s + (U.b s : ℂ) • U.H
noncomputable def T' (n : ℕ) (s : ℝ) : Op E := ∑ i ∈ Finset.range (n + 1), U.K' i s + (U.b' s : ℂ) • U.H
/-- The quiet state in which wave i comes in. -/
def door (i : ℕ) : Op E := U.p true i (U.S i)
/-- The energy of wave i with the zero point of W, in units in which it cannot be negative. -/
noncomputable def heat (n : ℕ) (s : ℝ) (u : E) : ℝ := (inner ℂ u (u + U.T n s u)).re

/-- The sign of a part of the state. -/
def sg (σ : Bool) : ℂ := if σ then 1 else -1

/-- **What is assumed.** No line says that an energy has an upper limit. Bounds are assumed for a wave in its quiet state only (quiet). Energies are bounded below (low, lowH), the
    expansion makes them smaller (thin, damp, damp₁), and waves do not act on each other or on the matter directly. -/
structure Holds : Prop where
  k0 : 0 < U.k
  r0 : 0 ≤ U.r
  ν0 : 0 < U.ν
  e0 : 0 ≤ U.e
  c0 : 0 ≤ U.c
  h0 : 0 ≤ U.h
  S0 : 0 < U.S 0
  mono : Monotone U.S
  room : ∀ i : ℕ, (i : ℝ) + 1 ≤ U.ν * U.S i ^ 2
  symK : ∀ i s, U.S i ≤ s → (U.K i s).IsSymmetric
  symK' : ∀ i s, U.S i ≤ s → (U.K' i s).IsSymmetric
  symH : U.H.IsSymmetric
  quiet : ∀ σ i s, U.S i ≤ s → Quiet (U.K i s) (U.K' i s) (U.W i s) (U.p σ i s) (U.ε i s) (U.r / s)
  same : ∀ i, U.p false i (U.S i) = U.p true i (U.S i)
  own : ∀ i s, U.S i ≤ s → Commute (U.K i s) (U.W i s)
  more : ∀ i s, U.S i ≤ s → ∀ u, ‖U.K i s u‖ ≤ ‖U.W i s u‖
  more' : ∀ i s, U.S i ≤ s → ∀ u, ‖U.K' i s u‖ ≤ U.r / s * ‖U.W i s u‖
  low : ∀ i s, U.S i ≤ s → ∀ u, -(U.ε i s * ‖u‖ ^ 2) ≤ (inner ℂ u (U.K i s u)).re
  thin : ∀ i s, U.S i ≤ s → ∀ u, (inner ℂ u (U.K' i s u)).re ≤ U.r / s * U.ε i s * ‖u‖ ^ 2
  lowH : ∀ u, -(U.h * ‖u‖ ^ 2) ≤ (inner ℂ u (U.H u)).re
  KK : ∀ i j, i ≠ j → ∀ s t, U.S i ≤ s → U.S j ≤ t → Commute (U.K i s) (U.K j t)
  KW : ∀ i j, i ≠ j → ∀ s t, U.S i ≤ s → U.S j ≤ t → Commute (U.K i s) (U.W j t)
  Kp : ∀ σ i j, i ≠ j → ∀ s t, U.S i ≤ s → U.S j ≤ t → Commute (U.K i s) (U.p σ j t)
  Kp' : ∀ σ i j, i ≠ j → ∀ s t, U.S i ≤ s → U.S j ≤ t → Commute (U.K' i s) (U.p σ j t)
  Wp : ∀ σ i j, i ≠ j → ∀ s t, U.S i ≤ s → U.S j ≤ t → Commute (U.W i s) (U.p σ j t)
  pp : ∀ σ τ i j, i ≠ j → ∀ s t, U.S i ≤ s → U.S j ≤ t → Commute (U.p σ i s) (U.p τ j t)
  HK : ∀ i s, U.S i ≤ s → Commute U.H (U.K i s)
  HW : ∀ i s, U.S i ≤ s → Commute U.H (U.W i s)
  Hp : ∀ σ i s, U.S i ≤ s → Commute U.H (U.p σ i s)
  mK : ∀ n i, i ≤ n → Moves (U.V n) (U.D n) (U.K i) (U.K' i)
  mW : ∀ n i, i ≤ n → Moves (U.V n) (U.D n) (U.W i) (U.W' i)
  mp : ∀ σ n i, i ≤ n → Moves (U.V n) (U.D n) (U.p σ i) (fun s => (-(sg σ) * I * (U.κ s / 2) : ℂ) • (U.K i s * U.p σ i s - U.p σ i s * U.K i s))
  mH : ∀ n, Moves (U.V n) (U.D n) (fun _ => U.H) (fun _ => 0)
  mb : ∀ n, Moves (U.V n) (U.D n) (fun s => (U.b s : ℂ) • U.H) (fun s => (U.b' s : ℂ) • U.H)
  md : ∀ n i, n < i → Moves (U.V n) (U.D n) (fun _ => U.door i) (fun _ => 0)
  damp : ∀ n i, i ≤ n → ∀ s ∈ U.D n, ∀ u, (inner ℂ (U.W i s u + U.T n s (U.W i s u)) (U.W' i s u)).re ≤ -(4 / 3 / s) * U.heat n s (U.W i s u) + U.c / s * U.ε i s * (Real.sqrt (U.heat n s (U.W i s u)) * Real.sqrt (U.heat n s u))
  damp₁ : ∀ i s, U.S i ≤ s → ∀ u, (inner ℂ (U.W i s u) (U.W' i s u)).re ≤ -(4 / 3 / s) * ‖U.W i s u‖ ^ 2 + U.c / s * U.ε i s * (‖U.W i s u‖ * ‖u‖)
  small : 3 / 2 * U.e * U.ν + U.h / (U.k * U.S 0) ^ 2 ≤ 1 / 2
  calm : 3 / 2 * U.r * U.e * U.ν + 2 * (U.h / (U.k * U.S 0) ^ 2) ≤ 1 / 12

/-- **A solution of the constraint** from arrival o on. The first waves and the matter may be in any state together. Each later wave is quiet at the start. -/
structure Run (o : ℕ) (x y : ℝ → E) : Prop where
  solves : ∀ n, o ≤ n → Solves (U.V n) (U.D n) U.κ (U.T n) x y
  quiet : ∀ i, o < i → U.door i (x (U.S o)) = x (U.S o) ∧ U.door i (y (U.S o)) = y (U.S o)
end World

variable {U : World E}

theorem rj {s a b c : ℝ} (hs : 0 < s) (h : a + b = c) : s ^ a * s ^ b = s ^ c := by rw [← Real.rpow_add hs, h]

namespace World.Holds
variable (h : U.Holds)
include h

theorem S_ge (i : ℕ) : U.S 0 ≤ U.S i := h.mono (Nat.zero_le i)
theorem Sp (i : ℕ) : 0 < U.S i := h.S0.trans_le (h.S_ge i)
theorem pos {i : ℕ} {s : ℝ} (hs : U.S i ≤ s) : 0 < s := (h.Sp i).trans_le hs
theorem ε0 {i : ℕ} {s : ℝ} (hs : 0 < s) : 0 ≤ U.ε i s := by have := h.Sp i; have := h.e0; unfold World.ε; positivity
theorem into {n i : ℕ} (l : i ≤ n) {s : ℝ} (hs : s ∈ U.D n) : U.S i ≤ s := (h.mono l).trans hs.1
theorem count {n : ℕ} {s : ℝ} (hs : U.S n ≤ s) : ((n + 1 : ℕ) : ℝ) ≤ U.ν * s ^ 2 := by
  have := h.room n; have := h.Sp n; have := h.ν0
  push_cast
  calc _ ≤ _ := h.room n
    _ ≤ _ := by gcongr

/-- The four sums over all waves that have come in. -/
theorem sums {n : ℕ} {s : ℝ} (hs : U.S n ≤ s) :
    ∑ i ∈ Finset.range (n + 1), U.ε i s ≤ 3 / 2 * U.e * U.ν ∧ ∑ i ∈ Finset.range (n + 1), U.ε i s ^ 2 ≤ 3 * U.e ^ 2 * U.ν / s ^ 2 ∧
      ∑ i ∈ Finset.range (n + 1), U.ε i s / U.S i ≤ 6 * U.e * U.ν / s ∧ ∑ i ∈ Finset.range (n + 1), U.S i ^ (-(11 / 6) : ℝ) ≤ 12 * U.ν * s ^ (1 / 6 : ℝ) := by
  have p := h.pos hs; have e0 := h.e0
  have ent := fun q q0 q1 => Wavelength.entries (q := q) h.ν0 h.Sp h.room p (h.count hs) q0 q1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have E := ent (2 / 3) (by norm_num) (by norm_num)
    have e1 : s ^ (-(4 / 3) : ℝ) * s ^ (2 * (2 / 3) : ℝ) = 1 := by rw [rj p (c := 0) (by norm_num), Real.rpow_zero]
    calc _ = U.e * s ^ (-(4 / 3) : ℝ) * ∑ j ∈ Finset.range (n + 1), U.S j ^ (2 * (2 / 3 - 1) : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [show (2 * (2 / 3 - 1) : ℝ) = -(2 / 3) by norm_num]; unfold World.ε; ring
      _ ≤ U.e * s ^ (-(4 / 3) : ℝ) * (U.ν / (2 / 3) * s ^ (2 * (2 / 3) : ℝ)) := mul_le_mul_of_nonneg_left E (by positivity)
      _ = 3 / 2 * U.e * U.ν * (s ^ (-(4 / 3) : ℝ) * s ^ (2 * (2 / 3) : ℝ)) := by ring
      _ = _ := by rw [e1, mul_one]
  · have E := ent (1 / 3) (by norm_num) (by norm_num)
    have e1 : s ^ (-(4 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ) * s ^ (2 * (1 / 3) : ℝ) = (s ^ 2)⁻¹ := by
      rw [rj p rfl, rj p rfl, ← Real.rpow_natCast s 2, ← Real.rpow_neg p.le]; norm_num
    calc _ = U.e ^ 2 * (s ^ (-(4 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)) * ∑ j ∈ Finset.range (n + 1), U.S j ^ (2 * (1 / 3 - 1) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have e : U.S j ^ (2 * (1 / 3 - 1) : ℝ) = U.S j ^ (-(2 / 3) : ℝ) * U.S j ^ (-(2 / 3) : ℝ) := by rw [rj (h.Sp j) rfl]; norm_num
          rw [e]; unfold World.ε; ring
      _ ≤ U.e ^ 2 * (s ^ (-(4 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)) * (U.ν / (1 / 3) * s ^ (2 * (1 / 3) : ℝ)) := mul_le_mul_of_nonneg_left E (by positivity)
      _ = 3 * U.e ^ 2 * U.ν * (s ^ (-(4 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ) * s ^ (2 * (1 / 3) : ℝ)) := by ring
      _ = _ := by rw [e1]; ring
  · have E := ent (1 / 6) (by norm_num) (by norm_num)
    have e1 : s ^ (-(4 / 3) : ℝ) * s ^ (2 * (1 / 6) : ℝ) = s⁻¹ := by rw [rj p (c := -1) (by norm_num), Real.rpow_neg_one]
    calc _ = U.e * s ^ (-(4 / 3) : ℝ) * ∑ j ∈ Finset.range (n + 1), U.S j ^ (2 * (1 / 6 - 1) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have e : U.S j ^ (2 * (1 / 6 - 1) : ℝ) = U.S j ^ (-(2 / 3) : ℝ) / U.S j := by
            rw [show (2 * (1 / 6 - 1) : ℝ) = -(2 / 3) - 1 by norm_num, Real.rpow_sub (h.Sp j), Real.rpow_one]
          rw [e]; unfold World.ε; ring
      _ ≤ U.e * s ^ (-(4 / 3) : ℝ) * (U.ν / (1 / 6) * s ^ (2 * (1 / 6) : ℝ)) := mul_le_mul_of_nonneg_left E (by positivity)
      _ = 6 * U.e * U.ν * (s ^ (-(4 / 3) : ℝ) * s ^ (2 * (1 / 6) : ℝ)) := by ring
      _ = _ := by rw [e1]; ring
  · have E := ent (1 / 12) (by norm_num) (by norm_num)
    rw [show (2 * (1 / 12 - 1) : ℝ) = -(11 / 6) by norm_num, show (2 * (1 / 12) : ℝ) = 1 / 6 by norm_num] at E
    exact E.trans (le_of_eq (by ring))

theorem b_le {s : ℝ} (hs : U.S 0 ≤ s) : 0 ≤ U.b s ∧ U.b s ≤ 1 / (U.k * U.S 0) ^ 2 := by
  have := h.k0; have := h.S0; have := h.S0.trans_le hs
  unfold World.b
  exact ⟨by positivity, by gcongr⟩

omit h in
/-- What wave i does not see. -/
theorem _root_.Realm.rest {n i : ℕ} (l : i ≤ n) (s : ℝ) : U.T n s - U.K i s = ∑ j ∈ (Finset.range (n + 1)).erase i, U.K j s + (U.b s : ℂ) • U.H ∧
    U.T' n s - U.K' i s = ∑ j ∈ (Finset.range (n + 1)).erase i, U.K' j s + (U.b' s : ℂ) • U.H := by
  have m : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  unfold World.T World.T'
  rw [← Finset.add_sum_erase _ _ m, ← Finset.add_sum_erase _ (fun j => U.K' j s) m]
  constructor <;> abel

theorem others {n i : ℕ} (l : i ≤ n) {s : ℝ} (hs : s ∈ U.D n) : Commute (U.T n s - U.K i s) (U.K i s) ∧ Commute (U.T n s - U.K i s) (U.W i s) ∧ (∀ σ, Commute (U.T n s - U.K i s) (U.p σ i s)) ∧ ∀ σ, Commute (U.T' n s - U.K' i s) (U.p σ i s) := by
  have hi := h.into l hs
  have g : ∀ j ∈ (Finset.range (n + 1)).erase i, j ≠ i ∧ U.S j ≤ s := fun j hj => ⟨Finset.ne_of_mem_erase hj, h.into (by have := Finset.mem_range.mp (Finset.mem_of_mem_erase hj); omega) hs⟩
  rw [(rest l s).1, (rest l s).2]
  exact ⟨(Commute.sum_left _ _ _ fun j hj => h.KK j i (g j hj).1 s s (g j hj).2 hi).add_left ((h.HK i s hi).smul_left _),
    (Commute.sum_left _ _ _ fun j hj => h.KW j i (g j hj).1 s s (g j hj).2 hi).add_left ((h.HW i s hi).smul_left _),
    fun σ => (Commute.sum_left _ _ _ fun j hj => h.Kp σ j i (g j hj).1 s s (g j hj).2 hi).add_left ((h.Hp σ i s hi).smul_left _),
    fun σ => (Commute.sum_left _ _ _ fun j hj => h.Kp' σ j i (g j hj).1 s s (g j hj).2 hi).add_left ((h.Hp σ i s hi).smul_left _)⟩

/-- A wave that has not come in does not see any energy. -/
theorem outside {n i : ℕ} (l : n < i) {s : ℝ} (hs : s ∈ U.D n) : Commute (U.T n s) (U.door i) :=
  (Commute.sum_left _ _ _ fun j hj => by
    have := Finset.mem_range.mp hj
    exact h.Kp true j i (by omega) s _ (h.into (by omega) hs) le_rfl).add_left ((h.Hp true i _ le_rfl).smul_left _)

theorem sumMoves {n : ℕ} (F : Finset ℕ) (hF : ∀ i ∈ F, i ≤ n) : Moves (U.V n) (U.D n) (fun s => ∑ i ∈ F, U.K i s) (fun s => ∑ i ∈ F, U.K' i s) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro v hv v' d
    exact ⟨by convert (U.V n).zero_mem using 1, fun s _ => by simpa using hasDerivWithinAt_const s (U.D n) (0 : E)⟩
  | insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h.mK n i (hF i (Finset.mem_insert_self i F))).add (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem mT (n : ℕ) : Moves (U.V n) (U.D n) (U.T n) (U.T' n) := (h.sumMoves _ fun i hi => by have := Finset.mem_range.mp hi; omega).add (h.mb n)

theorem symT {n : ℕ} {s : ℝ} (hs : s ∈ U.D n) : (U.T n s).IsSymmetric := fun u v => by
  have g : ∀ i ∈ Finset.range (n + 1), U.S i ≤ s := fun i hi => h.into (by have := Finset.mem_range.mp hi; omega) hs
  simp only [World.T, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, inner_add_left, inner_add_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_ofReal, h.symH u v]
  congr 1
  exact Finset.sum_congr rfl fun i hi => h.symK i s (g i hi) u v

/-- **The energy of all waves together is bounded below**, and the expansion can only slowly raise it. -/
theorem forms {n : ℕ} {s : ℝ} (hs : s ∈ U.D n) (u : E) : 1 / 2 * ‖u‖ ^ 2 ≤ U.heat n s u ∧ (inner ℂ u (U.T' n s u)).re ≤ 1 / 6 / s * U.heat n s u := by
  have g : ∀ i ∈ Finset.range (n + 1), U.S i ≤ s := fun i hi => h.into (by have := Finset.mem_range.mp hi; omega) hs
  have p := h.pos hs.1
  have b1 := h.b_le ((h.S_ge n).trans hs.1)
  have s1 := (h.sums hs.1).1
  have r0 := h.r0; have h0 := h.h0; have k0 := h.k0; have S0 := h.S0
  have u0 := sq_nonneg ‖u‖
  have e1 : (inner ℂ u (U.T n s u)).re = ∑ i ∈ Finset.range (n + 1), (inner ℂ u (U.K i s u)).re + U.b s * (inner ℂ u (U.H u)).re := by
    simp only [World.T, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, inner_add_right, inner_sum, inner_smul_right, add_re, re_sum, re_ofReal_mul]
  have e2 : (inner ℂ u (U.T' n s u)).re = ∑ i ∈ Finset.range (n + 1), (inner ℂ u (U.K' i s u)).re + U.b' s * (inner ℂ u (U.H u)).re := by
    simp only [World.T', LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, inner_add_right, inner_sum, inner_smul_right, add_re, re_sum, re_ofReal_mul]
  have bh : U.b s * U.h ≤ U.h / (U.k * U.S 0) ^ 2 := by
    calc _ ≤ 1 / (U.k * U.S 0) ^ 2 * U.h := mul_le_mul_of_nonneg_right b1.2 h0
      _ = _ := by ring
  have f1 : 1 / 2 * ‖u‖ ^ 2 ≤ U.heat n s u := by
    have t1 : -(∑ i ∈ Finset.range (n + 1), U.ε i s) * ‖u‖ ^ 2 ≤ ∑ i ∈ Finset.range (n + 1), (inner ℂ u (U.K i s u)).re := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i hi => h.low i s (g i hi) u
    have t2 := mul_le_mul_of_nonneg_left (h.lowH u) b1.1
    have t3 : (∑ i ∈ Finset.range (n + 1), U.ε i s + U.b s * U.h) * ‖u‖ ^ 2 ≤ 1 / 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith [h.small]) u0
    unfold World.heat
    rw [inner_add_right, add_re, e1]
    have t4 : (inner ℂ u u).re = ‖u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [t4]; linarith
  refine ⟨f1, ?_⟩
  have t1 : ∑ i ∈ Finset.range (n + 1), (inner ℂ u (U.K' i s u)).re ≤ U.r / s * (∑ i ∈ Finset.range (n + 1), U.ε i s) * ‖u‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_le_sum fun i hi => h.thin i s (g i hi) u
  have t2 : U.b' s * (inner ℂ u (U.H u)).re ≤ 2 / s * (U.b s * U.h) * ‖u‖ ^ 2 := by
    have : 0 ≤ 2 / s * U.b s := mul_nonneg (by positivity) b1.1
    have := mul_le_mul_of_nonneg_left (h.lowH u) this
    unfold World.b'; linarith
  rw [e2]
  calc _ ≤ U.r / s * (∑ i ∈ Finset.range (n + 1), U.ε i s) * ‖u‖ ^ 2 + 2 / s * (U.b s * U.h) * ‖u‖ ^ 2 := add_le_add t1 t2
    _ ≤ U.r / s * (3 / 2 * U.e * U.ν) * ‖u‖ ^ 2 + 2 / s * (U.h / (U.k * U.S 0) ^ 2) * ‖u‖ ^ 2 := by gcongr
    _ = 1 / s * (3 / 2 * U.r * U.e * U.ν + 2 * (U.h / (U.k * U.S 0) ^ 2)) * ‖u‖ ^ 2 := by ring
    _ ≤ 1 / s * (1 / 12) * ‖u‖ ^ 2 := by gcongr; exact h.calm
    _ = 1 / 6 / s * (1 / 2 * ‖u‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

theorem heat0 {n : ℕ} {s : ℝ} (hs : s ∈ U.D n) (u : E) : 0 ≤ U.heat n s u := le_trans (by positivity) (h.forms hs u).1

/-- What the energy of a curve says about its size. -/
theorem size {n : ℕ} {s : ℝ} (hs : s ∈ U.D n) (X Y : ℝ → E) : 0 ≤ energy (U.T n) X Y s ∧ ‖Y s‖ ≤ Real.sqrt (energy (U.T n) X Y s) ∧ ‖X s‖ ≤ 2 * Real.sqrt (energy (U.T n) X Y s) ∧
    ‖X s‖ + ‖Y s‖ ≤ 2 * Real.sqrt (energy (U.T n) X Y s) := by
  have f := (h.forms hs (X s)).1
  have e : energy (U.T n) X Y s = ‖Y s‖ ^ 2 + U.heat n s (X s) := rfl
  have p : 0 ≤ energy (U.T n) X Y s := by rw [e]; exact add_nonneg (sq_nonneg _) (h.heat0 hs _)
  have q := Real.sq_sqrt p
  have q0 := Real.sqrt_nonneg (energy (U.T n) X Y s)
  have nX := norm_nonneg (X s); have nY := norm_nonneg (Y s)
  refine ⟨p, Real.le_sqrt_of_sq_le (by rw [e]; nlinarith), ?_, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, q, e]; nlinarith
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, q, e]; nlinarith [sq_nonneg (‖X s‖ - 2 * ‖Y s‖)]
end World.Holds

#print axioms World.Holds.sums
#print axioms World.Holds.forms
#print axioms World.Holds.size
end Realm
