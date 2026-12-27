import Direction.Distinct

-- ClockDateLimitCompression.lean

/-!
Compress every joint physical effect to the logical ports using the tensor power of a rectangular isometry. The adversarial frame can be realized inside the occupied energy shell.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateLimit
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell pull)
open ShellSign (Allowed record dates outcome)
open UnitaryClock (Model total)
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (center prediction Inside Covers)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ}
variable {F G : I → X → ℂ} {f g : ℕ → X → ℂ} {H L : Y → ℝ}
variable {n m d t i j k s : ℕ} {v o : ℝ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)

def parallel (I : Type) [Fintype I] (E : Matrix Y X ℂ) :
    Matrix (I → Y) (I → X) ℂ := fun i j => ∏ k, E (i k) (j k)

omit [Fintype Y] in
theorem parallel_apply (E : Matrix Y X ℂ) (F : I → X → ℂ) :
    parallel I E *ᵥ tensor F = tensor (record E F) := by
  funext x
  simp only [parallel,ShellSign.record,tensor,Matrix.mulVec,dotProduct,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => E (x i) y * F i y)).symm

theorem isometry (I : Type) [Fintype I] (h : Iso E) : Iso (parallel I E) := by
  have v : (parallel I E)ᴴ * parallel I E = PortAverage.power I (Eᴴ * E) := by
    ext i j
    simp only [parallel,PortAverage.power,RayFrame.joint,Matrix.conjTranspose_apply,
      Complex.star_def,map_prod,Matrix.mul_apply,← prod_mul_distrib]
    exact (Fintype.prod_sum (fun k z => conj (E z (i k)) * E z (j k))).symm
  rw [FrameShell.Iso,v,show Eᴴ*E=1 from h,PortAverage.identity]

theorem compressed (E : Matrix Y X ℂ) (F : I → X → ℂ) (U : Mat X) (M : Operator (I → Y)) :
    ShellSign.read E M (view F U) = RayFrame.read (pull (parallel I E) M) (view F U) := by
  have e : (fun i => FrameShell.send E (view F U i)) =
      view (record E (fun i => U *ᵥ F i)) 1 := by
    funext i
    rw [view,view,ShellSign.record,RayFrame.send,RayFrame.send,Matrix.one_mulVec,ShellSign.projector]
  rw [ShellSign.read,e,RayFrame.read,RayFrame.read,RayFrame.combine,RayFrame.combine,
    ← FrameShell.probability_eq,ShellSign.projector,parallel_apply]
  simp only [Matrix.one_mulVec]

theorem transfer (h : Iso E) (l : Shell E L o) (q : SparseCycle.Best F G v)
    (M : Operator (I → Y)) (k : Effect M) (H : Y → ℝ) (τ : ℝ) :
    ∃ W, Allowed L W ∧ ShellSign.score E H M F G τ W ≤ v := by
  obtain ⟨U,y,z⟩ := q.2 _ (FrameShell.valid (isometry I h) k)
  have a : Allowed L (FrameShell.extension E U) := ⟨FrameShell.extended h y,FrameShell.law l U⟩
  obtain ⟨b,r⟩ := ShellSign.remove a H τ
  refine ⟨_,b,?_⟩
  rw [ShellSign.score,r,RayFrame.chance,RayFrame.rate,ShellSign.lift h,ShellSign.lift h,
    compressed,compressed]
  exact z

end ClockNetwork.DateLimit
end

-- ClockDateLimitStationary.lean

/-!
Exact four-port optimum for independent stationary pairs with an unknown real starting phase. An energy-preserving common frame already suffices for the upper bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateLimit
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell pull)
open ShellSign (Allowed record dates outcome)
open UnitaryClock (Model total)
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (center prediction Inside Covers)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ}
variable {F G : I → X → ℂ} {f g : ℕ → X → ℂ} {H L : Y → ℝ}
variable {n m d t i j k s : ℕ} {v o : ℝ}
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin m → ℕ} {C : Model U}

def Achieves (C : Model U) (x : X → ℂ) (r : Fin m → ℕ) (v : ℝ) :=
  ∃ M, Fits M ∧ ∀ τ W, BasisChange W → outcome C x (dates r) (-dates r) M τ W = v

def Ceiling (C : Model U) (x : X → ℂ) (r : Fin m → ℕ) (v : ℝ) :=
  ∀ M, Effect M → ∀ τ, ∃ W, Allowed (total C) W ∧ outcome C x (dates r) (-dates r) M τ W ≤ v

theorem Ceiling.weaken {w : ℝ} (h : Ceiling C x r v) (k : v ≤ w) : Ceiling C x r w := by
  intro M y τ
  obtain ⟨W,a,b⟩ := h M y τ
  exact ⟨_,a,b.trans k⟩

theorem physical {r : Fin 4 → ℕ}
    (h : FourDates.Value (SignWindow.run U x ∘ r) (SignWindow.run Uᴴ x ∘ r) v)
    (C : Model U) : Achieves C x r v ∧ Ceiling C x r v := by
  obtain ⟨M,k,y⟩ := (h _ _ (UnitaryClock.encoded C)).1
  constructor
  · refine ⟨M,k,fun τ W a => ?_⟩
    rw [ShellSign.actual,ShellSign.positive,ShellSign.negative,ShellSign.score]
    exact y _ (UnitaryAverage.compose a (UnitaryClock.shift _ τ))
  intro N z τ
  obtain ⟨W,u,b⟩ := transfer (UnitaryClock.encoded C) (UnitaryClock.shell C) h.original
    N z (UnitaryClock.localLaw C) τ
  exact ⟨W,u,by rw [ShellSign.actual,ShellSign.positive,ShellSign.negative]; exact b⟩

theorem shell {r : Fin 4 → ℕ} (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (h : Inside r s (d-1)) :
    let f := SignWindow.run U x
    let t := d-1
    let w := prediction f r s t
    (Achieves C x r w ∧ Ceiling C x r w) ∧
    w ≤ center f t ∧ (w = center f t ↔ Covers r s t) := by
  have y := (LastWindow.shell u e C d₀ p).mp q
  have a := SignWindow.clock u e
  have b := SignWindow.opposite u e
  have z := SignWindow.mirror u e
  have k := (LastWindow.classification a b z (by omega : Fintype.card X ≤ d-1+1)
    (by omega)).mpr y
  have j := FourDates.all a b z (by omega) (by omega) k h
  exact ⟨physical j.1 C,j.2⟩

end ClockNetwork.DateLimit
end

-- ClockDateLimitShort.lean

/-!
No pair of mirror inputs can convey a sign under a hidden basis. At three ports the central triangle attains the exact optimum, with arbitrary labels and any origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateLimit
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell pull)
open ShellSign (Allowed record dates outcome)
open UnitaryClock (Model total)
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (center prediction Inside Covers)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ}
variable {F G : I → X → ℂ} {f g : ℕ → X → ℂ} {H L : Y → ℝ}
variable {n m d t i j k s : ℕ} {v o : ℝ}
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin m → ℕ} {C : Model U}

theorem involution (p : Equiv.Perm (Fin m)) (h : m ≤ 2) : p*p=1 := by
  apply Equiv.ext
  intro i
  change p (p i) = i
  by_cases e : p i=i
  · rw [e,e]
  have b : p (p i) ≠ p i := p.injective.ne e
  omega

theorem few (u : BasisChange U) (e : dot x x=1) (C : Model U) (r : Fin m → ℕ)
    (h : m ≤ 2) : Ceiling C x r (1/2) := by
  let f := SignWindow.run U x ∘ r
  let g := SignWindow.run Uᴴ x ∘ r
  have a : Normal f := fun i => (SignWindow.clock u e).normal _
  have b : Normal g := fun i => (SignWindow.opposite u e).normal _
  have k : Mirror f g := fun i j => SignWindow.mirror u e _ _
  have l : RayFrame.Same f g := by
    by_contra w
    obtain ⟨p,y⟩ := (RayFrame.sign a b k).mp ((RayFrame.criterion a b).mpr w)
    exact y (SparseCycle.real (involution p h) f)
  intro M _ τ
  obtain ⟨W,p,z⟩ := ShellSign.always (UnitaryClock.encoded C) (UnitaryClock.shell C) l
    (UnitaryClock.localLaw C) τ M
  exact ⟨W,p,by rw [ShellSign.actual,ShellSign.positive,ShellSign.negative]; exact z⟩

theorem three (C : Model U) (e : dot x x=1) (r : Fin 3 → ℕ) :
    let v := LastSignal.success (SignWindow.run U x) (r 0) (r 1) (r 2)
    Achieves C x r v ∧ Ceiling C x r v := by
  have y := LastSignal.physical C e (r 0) (r 1) (r 2)
  have a : LastSignal.calendar (r 0) (r 1) (r 2) = r := by
    funext i; fin_cases i <;> rfl
  rw [a] at y
  obtain ⟨⟨M,_,k,u⟩,b⟩ := y
  exact ⟨⟨_,k,u⟩,b⟩

theorem central (u : BasisChange U) (e : dot x x=1) (C : Model U) (s t : ℕ) :
    let r := LastSignal.calendar s (s+t) (s+2*t)
    let v := center (SignWindow.run U x) t
    Achieves C x r v ∧ Ceiling C x r v := by
  have a := three C e (LastSignal.calendar s (s+t) (s+2*t))
  have b : LastSignal.success (SignWindow.run U x) s (s+t) (s+2*t) =
      center (SignWindow.run U x) t := by
    rw [LastSignal.success,LastSignal.center (SignWindow.clock u e)]
    rfl
  dsimp only
  rw [← b]
  exact a

end ClockNetwork.DateLimit
end

-- ClockDateLimitMinimum.lean

/-!
Among deterministic schedules with one independent input per distinct date, five are necessary and sufficient to improve strictly on the optimal triple in the first informative window.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateLimit
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell pull)
open ShellSign (Allowed record dates outcome)
open UnitaryClock (Model total)
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (center prediction Inside Covers)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ}
variable {F G : I → X → ℂ} {f g : ℕ → X → ℂ} {H L : Y → ℝ}
variable {n m d t i j k s : ℕ} {v o : ℝ}
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin m → ℕ} {C : Model U}

def Schedule (r : Fin m → ℕ) (s t : ℕ) :=
  Function.Injective r ∧ ∀ i, r i ∈ Set.Icc s (s+2*t)

theorem bound (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (h : Schedule r s (d-1)) (l : m ≤ 4) :
    Ceiling C x r (center (SignWindow.run U x) (d-1)) := by
  rcases (by omega : m ≤ 2 ∨ m=3 ∨ m=4) with a|rfl|rfl
  · apply (few u e C r a).weaken
    exact le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  · have w := (LastWindow.shell u e C d₀ p).mp q
    apply (three C e r).2.weaken
    rw [LastSignal.success,LastSignal.placement (SignWindow.clock u e) w.1 (by omega)
      (h.2 0) (h.2 1) (h.2 2)]
    split
    · exact le_rfl
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_nonneg _) (by positivity))
  have z := shell u e C d₀ p q (r:=r) (s:=s) h
  exact z.1.2.weaken z.2.1

def Improves (C : Model U) (x : X → ℂ) (t m : ℕ) : Prop :=
  ∃ (s : ℕ) (r : Fin m → ℕ), Schedule r s t ∧ ∃ M, Fits M ∧
    ∀ τ W, Allowed (total C) W →
      center (SignWindow.run U x) t < outcome C x (dates r) (-dates r) M τ W

theorem necessary (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (y : Improves C x (d-1) m) : 5 ≤ m := by
  obtain ⟨s,r,h,M,k,a⟩ := y
  by_contra l
  obtain ⟨W,b,z⟩ := bound u e C d₀ p q h (by omega) _ k.1 0
  exact (a 0 W b).not_ge z

theorem sufficient (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 3 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    Improves C x (d-1) 5 := by
  obtain ⟨a,b⟩ := FiveDates.inside (show 0 < 1 by omega) (show 1 < d-1 by omega)
  obtain ⟨M,k,w⟩ := (FiveDates.separation u e C d₀ p q).2 1 (by omega) (by omega)
  refine ⟨0,_,⟨a,fun i => ⟨Nat.zero_le _,by simpa only [zero_add] using b i⟩⟩,M,k,?_⟩
  intro τ W h
  rw [w τ W h.1]
  have g := (LastWindow.shell u e C d₀ (by omega)).mp q
  obtain ⟨n,j⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-1 ≠ 0)
  rw [j] at g ⊢
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model (SignWindow.clock u e) (by omega) g.1
  exact FiveDates.better c g

theorem minimum (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 3 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    IsLeast {m | Improves C x (d-1) m} 5 :=
  ⟨sufficient u e C d₀ p q,fun _ => necessary u e C d₀ (by omega) q⟩

end ClockNetwork.DateLimit
end

-- ClockDateLimitBoundary.lean

/-!
In dimension two the initial three dates exhaust the window. In dimension three an improvement with distinct dates uses every date. Larger dimensions already permit a proper subset.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateLimit
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell pull)
open ShellSign (Allowed record dates outcome)
open UnitaryClock (Model total)
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (center prediction Inside Covers)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ}
variable {F G : I → X → ℂ} {f g : ℕ → X → ℂ} {H L : Y → ℝ}
variable {n m d t i j k s : ℕ} {v o : ℝ}
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin m → ℕ} {C : Model U}

theorem capacity (h : Schedule r s t) : m ≤ 2*t+1 := by
  let a : Fin m → Fin (2*t+1) := fun i => ⟨r i-s,by have := (h.2 i).2; omega⟩
  have b : Function.Injective a := by
    intro i j q
    have l : r i - s = r j - s := congrArg Fin.val q
    have k := (h.2 i).1
    have y := (h.2 j).1
    exact h.1 (by omega)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a b

theorem range (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (h : Improves C x (d-1) m) : 5 ≤ m ∧ m ≤ 2*d-1 := by
  refine ⟨necessary u e C d₀ p q h,?_⟩
  obtain ⟨_,_,y,_⟩ := h
  have := capacity y
  omega

theorem possible (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    (∃ m, Improves C x (d-1) m) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨m,y⟩
    have := range u e C d₀ p q y
    omega
  exact fun b => ⟨_,sufficient u e C d₀ b q⟩

theorem subset (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    (∃ m, m < 2*d-1 ∧ Improves C x (d-1) m) ↔ 4 ≤ d := by
  constructor
  · rintro ⟨m,k,y⟩
    have := necessary u e C d₀ p q y
    omega
  exact fun _ => ⟨5,by omega,sufficient u e C d₀ (by omega) q⟩

end ClockNetwork.DateLimit
end
