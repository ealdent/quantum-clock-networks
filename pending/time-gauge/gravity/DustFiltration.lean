import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# A filtered complement of the range of a raising operator

At height n+1 select new vectors modulo the range of H in that level and the
previous level. Their increasing partial sums stay disjoint from the
range. Exhaustiveness makes the union a complement. The strict growth
hypothesis will allow induction on height when generating H-towers.
-/

noncomputable section
namespace DustEnergy
open Set Module

variable {W : Type} [AddCommGroup W] [Module ℂ W]

structure Filtration (H : Module.End ℂ W) (F : ℕ → Submodule ℂ W) : Prop where
  mono : Monotone F
  exhaustive : ∀ x, ∃ n, x ∈ F n
  base : F 0 = ⊥
  step : ∀ n x, x ∈ F n → H x ∈ F (n+1)
  strict : ∀ n x, x ∈ F (n+1) → H x ∈ F (n+1) → x ∈ F n

structure Towers (H : Module.End ℂ W) where
  Index : Type
  seed : Index → W
  basis : Module.Basis (Index × ℕ) ℂ W
  power : ∀ i n, basis (i,n) = (H^n) (seed i)

namespace Filtration
variable {H : Module.End ℂ W} {F : ℕ → Submodule ℂ W} (h : Filtration H F)

/-- All preimages drop a level. No bound on the height of x is required. -/
theorem lower (h : Filtration H F) (n : ℕ) (x : W) (hx : H x ∈ F (n+1)) : x ∈ F n := by
  obtain ⟨k,hk⟩ := h.exhaustive x
  have drop (m : ℕ) : x ∈ F (n+1+m) → x ∈ F n := by
    induction m with
    | zero => exact fun y => h.strict n x y hx
    | succ m ih =>
      exact fun y => ih (h.strict (n+1+m) x y (h.mono
        ((Nat.le_add_right (n+1) m).trans (Nat.le_succ _)) hx))
  exact drop k (h.mono (Nat.le_add_left _ _) hk)

theorem injective (h : Filtration H F) : Function.Injective H := by
  apply (injective_iff_map_eq_zero H).mpr
  intro x hx
  have p := h.lower 0 x (by rw [hx]; exact Submodule.zero_mem _)
  rwa [h.base, Submodule.mem_bot] at p

private def extra (H : Module.End ℂ W) (F : ℕ → Submodule ℂ W) (n : ℕ) :=
  ((LinearMap.range H ⊓ F (n+1)) ⊔ F n).exists_isCompl.choose

private theorem extra_compl (n : ℕ) :
    IsCompl ((LinearMap.range H ⊓ F (n+1)) ⊔ F n) (extra H F n) :=
  ((LinearMap.range H ⊓ F (n+1)) ⊔ F n).exists_isCompl.choose_spec

private def stage (H : Module.End ℂ W) (F : ℕ → Submodule ℂ W) : ℕ → Submodule ℂ W
  | 0 => ⊥
  | n+1 => stage H F n ⊔ (extra H F n ⊓ F (n+1))

private theorem stage_mono : Monotone (stage H F) :=
  monotone_nat_of_le_succ fun n => by change stage H F n ≤ stage H F n ⊔ _; exact le_sup_left

private theorem stage_le (h : Filtration H F) (n : ℕ) : stage H F n ≤ F n := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [stage]
    exact sup_le (ih.trans (h.mono (Nat.le_succ _))) inf_le_right

/-- The seed subspace is built level by level and need not be canonical. -/
def seeds (H : Module.End ℂ W) (F : ℕ → Submodule ℂ W) := ⨆ n, stage H F n

theorem disjoint (h : Filtration H F) : Disjoint (LinearMap.range H) (seeds H F) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hk
  obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed (stage H F) stage_mono.directed_le).mp hk
  clear hk
  induction n generalizing x with
  | zero => exact (Submodule.mem_bot ℂ).mp hn
  | succ n ih =>
    rw [stage] at hn
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hn
    have yn := h.stage_le n hy
    have zsum := (F (n+1)).add_mem (h.mono (Nat.le_succ n) yn) hz.2
    have rz : z ∈ (LinearMap.range H ⊓ F (n+1)) ⊔ F n :=
      Submodule.mem_sup.mpr ⟨y+z, ⟨hx,zsum⟩, -y, (F n).neg_mem yn, by
        rw [add_comm, ← add_assoc, neg_add_cancel, zero_add]⟩
    have e := Submodule.disjoint_def.mp (extra_compl n).disjoint z rz hz.1
    rw [e, add_zero] at hx ⊢
    exact ih _ hx hy

/-- A wave of height at most n+1 is H applied to a wave of height at
    most n, plus another wave at height at most n and a seed. -/
theorem peel (h : Filtration H F) (n : ℕ) (x : W) (hx : x ∈ F (n+1)) :
    ∃ y ∈ F n, ∃ z ∈ F n, ∃ k ∈ seeds H F, H y + z + k = x := by
  have d : x ∈ ((LinearMap.range H ⊓ F (n+1)) ⊔ F n) ⊔ extra H F n := by
    rw [(extra_compl n).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u,hu,k,hk,e⟩ := Submodule.mem_sup.mp d
  obtain ⟨r,hr,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨yr,eyr⟩ := hr
  obtain ⟨y,rfl⟩ := yr
  have ek : k ∈ F (n+1) := by
    rw [← e] at hx
    exact (Submodule.add_mem_iff_right _ ((F (n+1)).add_mem eyr
      (h.mono (Nat.le_succ _) hz))).mp hx
  refine ⟨y,h.lower n y eyr,z,hz,k,?_,e⟩
  apply le_iSup (stage H F) (n+1)
  rw [stage]
  exact le_sup_right (a := stage H F n) ⟨hk,ek⟩

/-- Filtered induction with separate steps for the new seeds and H. -/
theorem generate (h : Filtration H F) (K : Submodule ℂ W)
    (initial : seeds H F ≤ K) (closed : ∀ y ∈ K, H y ∈ K) : K = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨n,hx⟩ := h.exhaustive x
  induction n generalizing x with
  | zero =>
    rw [h.base, Submodule.mem_bot] at hx
    rw [hx]
    exact K.zero_mem
  | succ n ih =>
    obtain ⟨y,hy,z,hz,k,hk,rfl⟩ := h.peel n x hx
    exact K.add_mem (K.add_mem (closed y (ih _ Submodule.mem_top hy)) (ih _ Submodule.mem_top hz)) (initial hk)

theorem complement (h : Filtration H F) : IsCompl (LinearMap.range H) (seeds H F) := by
  refine ⟨h.disjoint, codisjoint_iff.mpr ?_⟩
  exact h.generate _ le_sup_right fun y _ => le_sup_left (b := seeds H F) ⟨y,rfl⟩

#print axioms lower
#print axioms injective
#print axioms disjoint
#print axioms peel
#print axioms generate
#print axioms complement
end Filtration
end DustEnergy
