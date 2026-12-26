import Formal.ClockInterveneMenuJoint
import Formal.ClockInterveneSeedProduct
import Formal.ClockInterveneBlend

/-! No preferred time origin and permission to forget a fair choice suffice. Iterate finitely many binary time-shift mixtures to obtain the exact stationary replacement, with no topological closure hypothesis. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
open Decision
variable [Fintype A] {R : Table A}

def freeOrigin (C : Table A → Prop) (H : A → ℝ) :=
  ∀ S, State S → C S → ∀ t : ℝ, C (Seed.turn H S t)

def fairDraw (C : Table A → Prop) :=
  ∀ R S, State R → State S → C R → C S → C (mix (1/2) R S)

def half (H : A → ℝ) (R : Table A) (g : ℝ) :=
  mix (1/2) R (Seed.turn H R (2/g))

omit [Fintype A] in
theorem kills (H : A → ℝ) (S : Table A) (x y : A) (e : H x ≠ H y) :
    half H S (H x - H y) x y = 0 := by
  have t := sub_ne_zero.mpr e
  rw [half,mix,Seed.turn,Pulse.kick,ratio,← mul_sub,div_mul_cancel₀ _ t,Seed.half_turn]
  push_cast
  ring

def randomOrigin (C : Table A → Prop) (H : A → ℝ) :=
  ∀ S, State S → C S → ∀ x y, H x ≠ H y → C (half H S (H x - H y))

theorem sufficient_draw {C : Table A → Prop} {H : A → ℝ}
    (a : freeOrigin C H) (b : fairDraw C) : randomOrigin C H :=
  fun S s c _ _ _ => b _ _ s (Seed.turning s _ _) c (a S s c _)

theorem eliminate {C : Table A → Prop} {H : A → ℝ} (r : State R)
    (c : C R) (z : randomOrigin C H) (G : Finset (A × A)) :
    ∃ S, State S ∧ C S ∧ cut H S = cut H R ∧
      ∀ x y, (x,y) ∈ G → H x ≠ H y → S x y = 0 := by
  induction G using Finset.induction_on with
  | empty => exact ⟨R,r,c,rfl,by simp⟩
  | @insert i G _ ih =>
    obtain ⟨x,y⟩ := i
    obtain ⟨S,s,d,h,u⟩ := ih
    by_cases b : H x = H y
    · refine ⟨S,s,d,h,fun p q e n => u _ _ ?_ n⟩
      rcases mem_insert.mp e with k|k
      · cases k
        contradiction
      exact k
    refine ⟨half H S (H x - H y),mix_state s (Seed.turning s _ _) (by norm_num)
        (by norm_num),z S s d x y b,?_,?_⟩
    · rw [← h]
      funext p q
      by_cases a : H p = H q
      · simp only [cut,if_true,half,mix,Seed.turn,Pulse.kick,a,Pulse.wave_unit]
        ring
      simp [cut,a]
    intro p q e n
    rcases mem_insert.mp e with k|k
    · cases k
      exact kills H S _ _ n
    simp [half,mix,Seed.turn,Pulse.kick,u p q k n]

theorem admissible {C : Table A → Prop} {H : A → ℝ} (r : State R)
    (c : C R) (z : randomOrigin C H) : C (cut H R) := by
  obtain ⟨S,_,d,h,u⟩ := eliminate r c z univ
  have f : Invariant H S := fun x y => u x y (mem_univ _)
  rwa [← h,cut_eq f]

theorem survives {C : Table A → Prop} {H : A → ℝ} (r : State R)
    (c : C R) (a : freeOrigin C H) (b : fairDraw C) : jointFit C H R :=
  (membership C H r).mpr (admissible r c (sufficient_draw a b))

/-- Without a privileged origin, ruling out every stationary preparation
requires forbidding some fair mixture of two individually admissible and
operationally indistinguishable preparations. -/
theorem forbidden {C : Table A → Prop} {H : A → ℝ} (r : State R)
    (c : C R) (a : freeOrigin C H) (e : ¬ C (cut H R)) :
    ∃ (S : Table A) (x y : A), H x ≠ H y ∧ State S ∧ C S ∧
      State (Seed.turn H S (2/(H x-H y))) ∧ C (Seed.turn H S (2/(H x-H y))) ∧
      jointRecords H R S ∧ jointRecords H R (Seed.turn H S (2/(H x-H y))) ∧
      ¬ C (half H S (H x - H y)) := by
  let D := fun S => C S ∧ cut H S = cut H R
  have z : ¬ randomOrigin D H := fun q =>
    e (admissible r (C := D) ⟨c,rfl⟩ q).1
  unfold randomOrigin at z
  push Not at z
  obtain ⟨S,s,⟨v,h⟩,x,y,b,k⟩ := z
  have g (t : ℝ) : cut H (Seed.turn H S t) = cut H R := by
    rw [← h]
    funext i j
    by_cases n : H i = H j <;> simp [cut,n,Seed.turn,Pulse.kick,Pulse.wave_unit]
  refine ⟨S,x,y,b,s,v,Seed.turning s _ _,a _ s v _,(identify r s).mpr h.symm,
    (identify r (Seed.turning s _ _)).mpr (g _).symm,?_⟩
  intro y₁
  apply k
  refine ⟨y₁,?_⟩
  rw [← h]
  funext i j
  by_cases n : H i = H j
  · simp only [cut,if_true,half,mix,Seed.turn,Pulse.kick,n,Pulse.wave_unit]
    ring
  simp [cut,n]

theorem local_survives [Fintype B] {C : Table (A × B) → Prop}
    {H : A → ℝ} {K : B → ℝ} {S : Table (A × B)} (r : State S)
    (c : C S) (a : freeOrigin C (sumLaw H K)) (b : fairDraw C) :
    fits C H K S :=
  ⟨_,cut_state _ r,admissible r c (sufficient_draw a b),fixed _ _,
    sufficient (remove _ _ _).symm⟩

end Menu

end ClockNetwork.Intervene.Visibility
