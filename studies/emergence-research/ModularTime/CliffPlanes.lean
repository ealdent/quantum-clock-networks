import ModularTime.CliffSign

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set Submodule
variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : I → Op H} {f : I → V} {g : H} {n : ℕ} {x y : V} {A B : Op H}

variable {T : Type*} {L : T → V →ₗ[ℝ] V} {U : T → Op H}
variable {K : Type*} {u v : K → V} {c s : K → T → ℝ}

structure Decomposition (f : I → V) (L : T → V →ₗ[ℝ] V)
    (u v : K → V) (c s : K → T → ℝ) : Prop where
  pair : ∀ k, Plane L (u k) (v k) (c k) (s k)
  first : ∀ k, u k ∈ span ℝ (range f)
  second : ∀ k, v k ∈ span ℝ (range f)
  generates : ∀ i, f i ∈ span ℝ (range u ∪ range v)

theorem lift_span {M : Submodule ℂ H} {S : Set V}
    (b : ∀ x ∈ S, ∃ A, Lift R f x A ∧ A g ∈ M)
    (t : x ∈ span ℝ S) : ∃ A, Lift R f x A ∧ A g ∈ M := by
  induction t using Submodule.span_induction with
  | mem _ p => exact b _ p
  | zero => exact ⟨0,.zero,M.zero_mem⟩
  | add _ _ _ _ a d =>
    obtain ⟨A,p,u⟩ := a
    obtain ⟨B,q,v⟩ := d
    exact ⟨A+B,p.add q,M.add_mem u v⟩
  | smul r _ _ a =>
    obtain ⟨A,p,u⟩ := a
    exact ⟨_,p.scale r,M.smul_mem (r:ℂ) u⟩

theorem axes_rank [Fintype K]
    (D : Stationary R f g U L) (a : ∀ i, Bit (R i)) (e : g≠0)
    (h : GramOn R g f 1) (p : Decomposition f L u v c s) :
    Module.Finite ℂ (firstSpace R g) ∧
    Module.finrank ℂ (firstSpace R g) ≤ Fintype.card K := by
  choose P hp using fun k => represent R (p.first k)
  let X := fun k => P k g
  let M := span ℂ (range X)
  have b : ∀ x ∈ range u ∪ range v, ∃ A, Lift R f x A ∧ A g ∈ M := by
    rintro _ (⟨k,rfl⟩|⟨k,rfl⟩)
    · exact ⟨P k,hp k,subset_span (mem_range_self (f:=X) _)⟩
    obtain ⟨Q,y⟩ := represent R (p.second k)
    obtain ⟨z,_,m,_⟩ := plane_sign D e a h (p.pair k) (hp k) y
    exact ⟨Q,y,m.symm ▸ M.smul_mem z (subset_span (mem_range_self (f:=X) k))⟩
  have q : firstSpace R g ≤ M := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨A,t,w⟩ := lift_span b (p.generates i)
    change R i g ∈ M
    rwa [← t.eq (.label i) a h (root_mem R g 1)]
  haveI : Module.Finite ℂ M := Module.Finite.span_of_finite _ (finite_range _)
  exact ⟨Module.Finite.of_injective (Submodule.inclusion q) (Submodule.inclusion_injective q),
    (Submodule.finrank_mono q).trans (finrank_range_le_card (R:=ℂ) X)⟩

/-- The stationary cutoff in real rotating-plane form. The candidate can
use arbitrary labels and any collection of rotations covering the first
vectors. With at most n+2 planes and n≥1, n+3 is enough. -/
theorem stationary_cutoff [Fintype K]
    (D : Stationary R f g U L) (a : ∀ i, Bit (R i)) (unit : ‖g‖=1)
    (other : ∀ i, ∃ j, R j= -R i ∧ f j= -f i)
    (p : Decomposition f L u v c s) (lo : 1 ≤ n) (size : Fintype.card K ≤ n+2)
    (ok : ∀ l, List.length l ≤ n+3 →
      ‖branch R g l‖^2 = record (fun i j => ⟪f i,f j⟫_ℝ) l)
    (l : List I) : ‖branch R g l‖^2 = record (fun i j => ⟪f i,f j⟫_ℝ) l := by
  let C := fun i j => ⟪f i,f j⟫_ℝ
  have sym : ∀ i j, C i j=C j i := fun _ _ => real_inner_comm _ _
  have opp : ∀ i, ∃ j, R j= -R i ∧ ∀ t, C j t= -C i t := by
    intro i
    obtain ⟨j,t,r⟩ := other i
    exact ⟨j,t,by intro t; simp only [C,r,inner_neg_left]⟩
  have h : GramOn R g f 1 := fun i j x y => truncated a sym opp ok i j x (mono lo y)
  have e : g≠0 := fun b => by simp [b] at unit
  obtain ⟨fin,r⟩ := axes_rank D a e h p
  exact certify a unit sym opp (r.trans size) ok l

end ModularTime.Clifford

