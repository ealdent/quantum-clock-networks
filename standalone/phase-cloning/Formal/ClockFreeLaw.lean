import Formal.ClockLocalForm
import Formal.ClockWallCoherence

/-!
Record events after eliminating every input register. Any hidden unit
color vector at each position gives one and the same row law, and the
energy controls distance to this family with no dependence on q.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Intervention Readout
variable (h : Program.Field (ZMod n)) (e : (n:ZMod q) ≠ 0)
variable (u : Psi n q)
variable (P : Word (graph n) Bool → Prop)

def chance := hit (fun z => P z.2) u
def standard := Program.prob (parity (graph n)) h (fun _ a => P a.2)

theorem take_rows {B : Type} [Fintype B]
    (v : Wall.Wave n q B) (f : Wall.Space n q B → ℂ)
    (k : ∀ z, ∑ p, Complex.normSq (v p z) = Complex.normSq (f z))
    (A : Wall.Space n q B → Prop) :
    ∀ inst : Fintype (Wall.Space n q B), Wall.report v (fun _ z => A z) =
      ∑ z ∈ @univ _ inst, if A z then Complex.normSq (f z) else 0 := by
  let std : Fintype (Wall.Space n q B) := inferInstance
  intro inst
  have eq := Subsingleton.elim inst std
  subst inst
  rw [Wall.report,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases b : A z <;> simp [b,k]

theorem rows : Wall.report (encode h q u) (fun _ z => P z.2) = chance u P :=
  take_rows (encode h q u) u (row h u) (fun z => P z.2) (inferInstance : Fintype (Basis n q))

def ideal (d : Wall.Index n q → ℂ) :=
  sheet h (fun r => level (fixed (graph n)) * d r)

variable (d : Wall.Index n q → ℂ) (s : Wall.Aligned d)
include e

omit [NeZero q] in
theorem ideal_image : encode h q (ideal h d) =
    Wall.embed d (Program.ground (parity (graph n)) h) := by
  have k : level (fixed (graph n)) ≠ 0 := by
    have t := count_pos (fixed (graph n))
    have a : 0 < Complex.normSq (level (fixed (graph n))) := by rw [level_sq]; positivity
    exact fun b => by rw [b,map_zero] at a; exact (lt_irrefl _ a)
  funext p z
  rw [ideal,image h e,Wall.scaled]
  simp only [div_self k,one_mul]

include s in
theorem ideal_unit : weight (ideal h d) = 1 := by
  rw [← isometry h,ideal_image h e,Wall.embed_mass e d _ s]
  exact (Program.normalized _ h (track n)).1

include s in
theorem ideal_law : chance (ideal h d) P = standard h P := by
  rw [← rows h,ideal_image h e,Wall.embed,Wall.report,standard,Program.prob]
  refine sum_congr rfl fun p _ => ?_
  rw [Wall.sum_fibers e]
  refine (congrArg₂ (· + ·) ?_ (sum_eq_zero ?_)).trans (add_zero _)
  · simp only [Wall.assembled e]
    refine sum_congr rfl fun a _ => ?_
    simp only [Wall.put,Complex.normSq_mul]
    by_cases k : P a.2
    · simp only [if_pos k,← sum_mul]
      rw [show (∑ c, Complex.normSq (d (a.1,c))) = 1 from s _,one_mul]
    simp [k]
  intro z _
  by_cases k : Wall.Single z.1 <;> simp [Wall.assemble,k]

theorem approximation :
    ∃ b : Wall.Index n q → ℂ, Wall.Aligned b ∧ ∃ c : ℂ,
      weight (u - c • ideal h b) ≤ Wall.amplification n * localEnergy h u := by
  obtain ⟨b,s,a,r⟩ := Wall.aligned_fit (parity (graph n)) h e (encode h q u)
  rw [Wall.scaled,← ideal_image h e] at r
  refine ⟨b,s,a / level (fixed (graph n)),?_⟩
  rw [← isometry h,map_sub,map_smul,← physical]
  exact r

theorem accuracy (unit : weight u = 1) :
    (standard h P - chance u P)^2 ≤ Wall.amplification n * localEnergy h u := by
  rw [← rows h,← physical]
  exact Wall.accuracy _ h e _ _ _ (fun _ _ _ => Iff.rfl) ((isometry h u).trans unit)

end ClockNetwork.Fresh
