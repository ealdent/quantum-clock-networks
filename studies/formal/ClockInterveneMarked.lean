import Formal.ClockInterveneBins

/-! An exact answer for an arbitrary unread test of memory.
One alternative must work both when the observers turn the record
on and when they skip it, or retain only part of its information. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {I M K : Type} [Fintype I] [Fintype M] {h : I → ℝ} {E : M → ℝ}

theorem sealed_state {A : Type} [Fintype A] (f : M → K) {ρ : Table (A × M)}
    (s : State ρ) : State (sealed f ρ) := by
  let u : M → Set.range f := fun m => ⟨f m,m,rfl⟩
  have a := emit_state s (writes_once u)
  rw [ignored] at a
  have e : sealed u ρ = sealed f ρ := by
    funext i j
    simp only [sealed,Subtype.ext_iff,u]
  rwa [e] at a

def Weaker (f g : M → K) := ∀ m n, f m = f n → g m = g n

/-- One physical explanation of all coarsenings. The channel, port
state, memory and clock state cannot depend on which label is used. -/
def CanPass (h : I → ℝ) (E : M → ℝ) (f : M → K) :=
  ∃ (F D : Type) (_ : Fintype F) (_ : Fintype D)
    (J : F → ℝ) (G : D → ℝ) (ρ : Table (Duo I × M)) (τ : Table F)
    (V : Send (M × F) (Duo I) D),
    State ρ ∧ State τ ∧
    Invariant (sumLaw (first h) (sumLaw E J)) (load ρ τ) ∧
    Isometry V ∧ Conserves (sumLaw E J) (last h) G V ∧
    ∀ g, Weaker f g → Same (emit (load (sealed g ρ) τ) V) (freshSource I)

variable [Nonempty I]

theorem need_one_bin {F D : Type} [Fintype F] [Fintype D]
    (f : M → K) {ρ : Table (Duo I × M)} {τ : Table F} (s : State ρ) (n : State τ)
    (p : Invariant (sumLaw (first h) E) ρ)
    {V : Send (M × F) (Duo I) D} (i : Isometry V)
    (a : Same (emit (load (sealed f ρ) τ) V) (freshSource I)) :
    RoomFor (required h) E f := by
  have out := emit_state (load_state (sealed_state f s) n) i
  have d := moments out fresh_valid.1 a
  obtain ⟨K,u,T,v⟩ := absorb n V (sealed f ρ)
  rw [v,exact_readings.1,exact_readings.2] at d
  by_contra bad
  have b := bin_bound f screen s p T (incomplete bad)
  rw [d.1,d.2,← div_eq_mul_inv] at b
  have q : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  apply b.not_gt
  apply (div_lt_one q).mpr
  exact_mod_cast Nat.sub_lt (Fintype.card_pos (α := I)) Nat.one_pos

theorem record_iff (e : Function.Injective h) (f : M → K) :
    CanPass h E f ↔ RoomFor (required h) E f := by
  constructor
  · rintro ⟨F,D,r,u,J,G,ρ,τ,V,s,n,p,i,_,a⟩
    exact need_one_bin f s n ((load_stationary s n).mp p).1 i (a f (fun _ _ z => z))
  rintro ⟨t,l,m⟩
  choose v eq using m
  let c : Layout h E := ⟨v,t,fun j => (eq j).1⟩
  refine ⟨Option (Duo I),c.Env ⊕ M,inferInstance,inferInstance,freshEnergy (last h),
    outEnergy c.power E,outer c.start,emptyPort _,device c.dispenser,c.initial,empty_valid,
    c.stationary_branch,device_iso (c.isometry e),device_energy c.energy,?_⟩
  intro g k
  have r : ∀ x y, g (c.f x) = g (c.f y) := fun x y =>
    k _ _ ((eq x).2.trans (eq y).2.symm)
  rw [c.passes_unseen r]
  exact stable_same _ _

theorem detects_every_size (e : Function.Injective h) (n : 1 < Fintype.card I)
    {f : M → K} (r : Resolves E f) : ¬ CanPass h E f := by
  rw [record_iff e]
  rintro ⟨t,u,v⟩
  obtain ⟨x,y,b⟩ := Fintype.one_lt_card_iff.mp n
  obtain ⟨i,p,q⟩ := v x
  obtain ⟨j,a,c⟩ := v y
  have z := r i j (q.trans c.symm)
  exact b (required_inj e (by linarith))

end ClockNetwork.Intervene.Carrier
