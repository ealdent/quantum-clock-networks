import Formal.ClockQuantum

/-!
A probability is a sum in the normalized ground state, without
conditioning on a complete history. To bound it, retain a set of
local records and compare the energy after removing their flips.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] [Fintype B]

def keep (P : Word G B → Prop) (u : Word G B → ℝ) (x : Word G B) :=
  if P x then u x else 0

def chance (f : Policy G B) (P : Word G B → Prop) :=
  mass (keep P (wave f univ))

/-- The event cannot change if only registers outside S are edited. -/
def Local (S : Finset V) (P : Word G B → Prop) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → P x → P y

def flux (f : Policy G B) (P : Word G B → Prop) (i : V) : ℝ :=
  (full f {i}).pair (keep P (wave f univ)) (wave f univ)

variable {f : Policy G B} {S : Finset V} {P Q : Word G B → Prop}

theorem chance_sum (f : Policy G B) (P : Word G B → Prop) :
    chance f P = ∑ x, if P x then wave f univ x ^ 2 else 0 := by
  simp [chance,mass,keep,ite_pow]

theorem chance_nn (f : Policy G B) (P : Word G B → Prop) : 0 ≤ chance f P := mass_nn _

theorem chance_all (f : Policy G B) : chance f (fun _ => True) = 1 := by
  simpa [chance_sum] using (show (∑ x, wave f univ x ^ 2) = 1 from wave_unit f _)

theorem chance_mono (f : Policy G B) (h : ∀ x, P x → Q x) : chance f P ≤ chance f Q := by
  rw [chance_sum,chance_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases a : P x
  · simp [a,h x a]
  simp only [if_neg a]
  split <;> first | exact le_rfl | exact sq_nonneg _

theorem chance_rest (f : Policy G B) (h : ∀ x, P x → Q x) :
    chance f (fun x => Q x ∧ ¬P x) = chance f Q - chance f P := by
  rw [chance_sum,chance_sum,chance_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases a : P x
  · simp [a,h x a]
  simp [a]

theorem flux_expand (f : Policy G B) (P : Word G B → Prop) (i : V) :
    flux f P i = ∑ x, ∑ y, if P x ∧ Flip f i x y then wave f univ x * wave f univ y else 0 := by
  unfold flux Kernel.pair
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [full,hops,id_eq,Neighbours,mem_singleton,exists_eq_left,keep]
  split_ifs <;> simp_all

theorem flux_zero (f : Policy G B) (P : Word G B → Prop) (i : V)
    (h : ∀ x y, P x → Flip f i x y → False) : flux f P i = 0 := by
  rw [flux_expand]
  exact sum_eq_zero fun x _ => sum_eq_zero fun y _ => if_neg fun a => h x y a.1 a.2

theorem event_pair (f : Policy G B) (P : Word G B → Prop) :
    (full f univ).pair (keep P (wave f univ)) (wave f univ) = score G univ * chance f P := by
  rw [Kernel.pair_apply,chance_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [wave_eigen]
  by_cases a : P x <;> simp [keep,a]
  ring

theorem outside_pair (f : Policy G B) (p : Local S P) (u : Word G B → ℝ) :
    (full f (univ \ S)).pair (keep P u) u = (full f (univ \ S)).form (keep P u) := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : Neighbours f (univ \ S) x y
  · obtain ⟨i,a,b⟩ := h
    by_cases k : P x
    · have l : P y := p x y (fun j hj => (b.elsewhere (by
        rintro rfl; exact (mem_sdiff.mp a).2 hj)).symm) k
      simp [keep,l]
    simp [keep,k]
  have e : (full f (univ \ S)).val x y = 0 := if_neg h
  rw [e]; simp

theorem pair_sum (f : Policy G B) (S : Finset V) (u v : Word G B → ℝ) :
    (full f S).pair u v = ∑ i ∈ S, (full f {i}).pair u v := by
  simp only [full,Kernel.pair,hop_sum,sum_singleton,id_eq,sum_mul]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem price_event (f : Policy G B) (p : Local S P) :
    price G S * chance f P ≤ ∑ i ∈ S, flux f P i := by
  let u := wave f univ
  let v := keep P u
  have decomp : (full f univ).pair v u = (full f (univ \ S)).pair v u + ∑ i ∈ S, flux f P i := by
    rw [pair_sum,pair_sum]
    exact (sum_sdiff (s₁ := S) (s₂ := univ) (subset_univ _) (f := fun i => flux f P i)).symm
  rw [event_pair,outside_pair f p] at decomp
  have g := score_diff G univ S
  rw [univ_inter] at g
  have k : (full f (univ \ S)).form (keep P (wave f univ)) ≤ score G (univ \ S) * chance f P :=
    full_bound f _ _
  linarith [mul_le_mul_of_nonneg_right g (chance_nn f P)]

end ClockNetwork
