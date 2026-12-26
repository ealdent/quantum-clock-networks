import Formal.ClockInterveneCapacity

/-! A fresh system is free to the second device only if it
is independent of the clocks and the memory. No bound is placed on
its spectrum, dimension, purity or the operation performed with it. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

variable {A M F B D : Type}

/-- Order the factors for the second machine to act on M and F. -/
def load (ρ : Table (A × M)) (τ : Table F) : Table (A × M × F) :=
  fun x y => ρ (x.1,x.2.1) (y.1,y.2.1) * τ x.2.2 y.2.2

variable [Fintype A] [Fintype M] [Fintype F]
variable {ρ : Table (A × M)} {τ : Table F}

theorem load_state (s : State ρ) (n : State τ) : State (load ρ τ) := by
  constructor
  · have a := n.one
    unfold total at a
    have b := s.one
    rw [total,Fintype.sum_prod_type] at b
    simpa only [total,Fintype.sum_prod_type,load,← mul_sum,a,mul_one] using b
  exact lift_pos (tensor_state s n).gram (fun x : A × M × F => ((x.1,x.2.1),x.2.2))

theorem load_stationary {H : A → ℝ} {E : M → ℝ} {J : F → ℝ}
    (s : State ρ) (n : State τ) :
    Invariant (sumLaw H (sumLaw E J)) (load ρ τ) ↔
    Invariant (sumLaw H E) ρ ∧ Invariant J τ := by
  have eq : Invariant (sumLaw H (sumLaw E J)) (load ρ τ) ↔
      Invariant (sumLaw (sumLaw H E) J) (tensor ρ τ) := by
    constructor
    · rintro g ⟨⟨a,m⟩,f⟩ ⟨⟨b,k⟩,l⟩ e
      exact g (a,m,f) (b,k,l) (by simpa [sumLaw,add_assoc] using e)
    rintro g ⟨a,m,f⟩ ⟨b,k,l⟩ e
    exact g ((a,m),f) ((b,k),l) (by simpa [sumLaw,add_assoc] using e)
  rw [eq]
  constructor
  · intro e
    have p := left_fixed e
    have q := right_fixed e
    rw [(marginals s n).1] at p
    rw [(marginals s n).2] at q
    exact ⟨p,q⟩
  exact fun e => tensor_fixed e.1 e.2

variable [Fintype D]

omit [Fintype A] in
/-- Fold the independently supplied state into a finite Kraus family. -/
theorem absorb (n : State τ) (V : Send (M × F) B D) (ρ : Table (A × M)) :
    ∃ (K : Type) (_ : Fintype K) (T : Send M B K), emit (load ρ τ) V = emit ρ T := by
  obtain ⟨R,u,w,g⟩ := n.gram
  refine ⟨R × D,inferInstance,fun m b k => ∑ f, w f k.1 * V (m,f) b k.2,?_⟩
  funext x y
  simp only [emit,Fintype.sum_prod_type,load]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [g,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  conv_rhs =>
    enter [2,r]
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem full_lower {I : Type} [Fintype I] [Nonempty I]
    {h : I → ℝ} {E : M → ℝ} {J : F → ℝ}
    {p : Table (Duo I × M)} (s : State p) (n : State τ)
    (a : Invariant (sumLaw (first h) (sumLaw E J)) (load p τ))
    {V : Send (M × F) (Duo I) D} (i : Isometry V)
    (e : Same (emit (load p τ) V) (freshSource I)) : Fits (required h) E := by
  have out := emit_state (load_state s n) i
  obtain ⟨K,u,T,v⟩ := absorb n V p
  rw [v] at out e
  exact against_any_channel s ((load_stationary s n).mp a).1 out e

end ClockNetwork.Intervene.Carrier
