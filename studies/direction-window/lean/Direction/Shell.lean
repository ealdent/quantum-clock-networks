import Direction.Examples

-- ClockShellSignIsometry.lean

/-!
A clock embedding does not change a single cycle product. This holds without requiring that it fill its entire energy shell.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}

def record (E : Matrix Y X ℂ) (f : I → X → ℂ) (i : I) := E *ᵥ f i

theorem inner (e : Iso E) (a b : X → ℂ) :
    dot (E *ᵥ a) (E *ᵥ b) = dot a b := by
  change star (E *ᵥ a) ⬝ᵥ (E *ᵥ b) = star a ⬝ᵥ b
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    show Eᴴ * E = 1 from e,Matrix.one_mulVec]

omit [Fintype Y] in
theorem projector (E : Matrix Y X ℂ) (x : X → ℂ) :
    FrameShell.send E (ray x) = ray (E *ᵥ x) := by
  rw [FrameShell.send,ray,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,ray,Matrix.star_mulVec]

omit [Fintype I] in
theorem normal (e : Iso E) (u : Normal f) : Normal (record E f) :=
  fun i => (inner e _ _).trans (u i)

theorem loop (e : Iso E) (p : Equiv.Perm I) (f : I → X → ℂ) :
    loopValue p (record E f) = loopValue p f := by
  simp only [loopValue,record,inner e]

theorem test (e : Iso E) (u : Normal f) (v : Normal g) :
    Beats (record E f) (record E g) ↔ Beats f g := by
  rw [exact_test (normal e u) (normal e v),exact_test u v]
  simp only [loop e]

end ClockNetwork.ShellSign
end

-- ClockShellSignObstruction.lean

/-!
A common basis match still rules out an advantage when adversarial frames must exactly conserve energy. Pull the continuous decision function back along the embedding and extend the adverse logical frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}

def Allowed (L : Y → ℝ) (W : Mat Y) :=
  BasisChange W ∧ Commute (Epoch.law L) W

def read (E : Matrix Y X ℂ) (M : Operator (I → Y)) (A : I → Mat X) :=
  RayFrame.read M (fun i => FrameShell.send E (A i))

theorem continuous (E : Matrix Y X ℂ) (M : Operator (I → Y)) :
    Continuous (read E M) := by
  have p : Continuous (fun A : I → Mat X => fun i => FrameShell.send E (A i)) := by
    refine continuous_pi fun i => ?_
    have t : Continuous (fun A : I → Mat X => A i) := continuous_apply i
    exact ((continuous_const (y:=E)).matrix_mul t).matrix_mul (continuous_const (y:=Eᴴ))
  exact (read_continuous M).comp p

theorem lift (e : Iso E) (f : I → X → ℂ) (U : Mat X) (M : Operator (I → Y)) :
    RayFrame.read M (view (record E f) (FrameShell.extension E U)) =
      read E M (view f U) := by
  unfold read
  congr 1
  funext i
  rw [view,record,← projector,FrameShell.on_image e,view]

theorem adverse (e : Iso E) (k : Shell E L r) (p : RayFrame.Same f g) (M : Operator (I → Y)) :
    ∃ W, Allowed L W ∧ RayFrame.chance M (record E f) (record E g) W ≤ 1/2 := by
  obtain ⟨U,u,b⟩ := RayFrame.obstruction p (continuous E M)
  refine ⟨_,⟨FrameShell.extended e u,FrameShell.law k U⟩,?_⟩
  rw [RayFrame.chance,RayFrame.rate,lift e,lift e]
  exact b

end ClockNetwork.ShellSign
end

-- ClockShellSignOrigin.lean

/-!
Unknown starting phase and unknown frame can be combined without changing the admissible class. A negative result holds even at each fixed start.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}
variable {M : Operator (I → Y)} {W : Mat Y} {H : Y → ℝ}

open UnitaryClock (phases)

def score (E : Matrix Y X ℂ) (H : Y → ℝ) (M : Operator (I → Y))
    (f g : I → X → ℂ) (t : ℝ) (W : Mat Y) :=
  RayFrame.chance M (record E f) (record E g) (W * phases H t)

theorem phase_allowed (L H : Y → ℝ) (t : ℝ) : Allowed L (phases H t) := by
  refine ⟨UnitaryClock.shift H t,?_⟩
  rw [Commute,SemiconjBy,Epoch.law,UnitaryClock.phases,Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem remove (u : Allowed L W) (H : Y → ℝ) (t : ℝ) :
    Allowed L (W * phases H (-t)) ∧ W * phases H (-t) * phases H t = W := by
  have k := phase_allowed L H (-t)
  refine ⟨⟨UnitaryAverage.compose u.1 k.1,u.2.mul_right k.2⟩,?_⟩
  rw [mul_assoc,← UnitaryClock.sum_time,neg_add_cancel,UnitaryClock.zero,mul_one]

theorem always (e : Iso E) (k : Shell E L r) (p : RayFrame.Same f g)
    (H : Y → ℝ) (t : ℝ) (M : Operator (I → Y)) :
    ∃ W, Allowed L W ∧ score E H M f g t W ≤ 1/2 := by
  obtain ⟨W,u,b⟩ := adverse e k p M
  obtain ⟨l,a⟩ := remove u H t
  exact ⟨_,l,by rw [score,a];exact b⟩

def Wins (E : Matrix Y X ℂ) (L H : Y → ℝ) (f g : I → X → ℂ) :=
  ∃ M, Fits M ∧ ∀ t W, Allowed L W → 1/2 < score E H M f g t W

theorem exact_test (e : Iso E) (k : Shell E L r) (u : Normal f) (v : Normal g)
    (H : Y → ℝ) : Wins E L H f g ↔ Beats f g := by
  constructor
  · rintro ⟨M,_,w⟩
    apply (criterion u v).mpr
    intro h
    obtain ⟨W,c,b⟩ := always e k h H 0 M
    exact (w 0 W c).not_ge b
  intro a
  obtain ⟨M,p,h⟩ := (test e u v).mpr a
  exact ⟨_,p,fun t _ y => h _ (UnitaryAverage.compose y.1 (UnitaryClock.shift H t))⟩

end ClockNetwork.ShellSign
end

-- ClockShellSignCalendar.lean

/-!
Relate actual input density matrices at arbitrary real dates to the vectors used by the common-frame theorem. Both hypotheses use the same unknown time origin and frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}
variable {M : Operator (I → Y)} {W : Mat Y} {H : Y → ℝ}
open UnitaryClock (localLaw total)
variable {C : Model U} {a b : I → ℝ}

def list (C : Model U) (x : X → ℂ) (a : I → ℝ) (i : I) := drive C (a i) *ᵥ x

def inputs (C : Model U) (x : X → ℂ) (a : I → ℝ) (t : ℝ) (W : Mat (X × X)) :=
  fun i => changeBasis W (UnitaryClock.source C (ray x) (t+a i))

def outcome (C : Model U) (x : X → ℂ) (a b : I → ℝ) (M : Operator (I → X × X))
    (t : ℝ) (W : Mat (X × X)) :=
  (RayFrame.read M (inputs C x a t W) + 1 - RayFrame.read M (inputs C x b t W)) / 2

def Detectable (C : Model U) (x : X → ℂ) (a b : I → ℝ) :=
  ∃ M, Fits M ∧ ∀ t W, Allowed (total C) W → 1/2 < outcome C x a b M t W

omit [Fintype I] in
theorem prepared (C : Model U) (e : dot x x = 1) (a : I → ℝ) : Normal (list C x a) :=
  fun i => (preserve (UnitaryClock.unitary C.valid C.F (a i)) x x).trans e

omit [Fintype I] in
theorem underlying (C : Model U) (x : X → ℂ) (a : I → ℝ) (t : ℝ) (W : Mat (X × X)) :
    inputs C x a t W =
      view (record (embed C) (list C x a)) (W * UnitaryClock.phases (localLaw C) t) := by
  funext i
  have g : drive C (t+a i) = drive C t * drive C (a i) := UnitaryClock.group C.valid _ _ _
  rw [inputs,UnitaryClock.translate,RayFrame.send,projector,g,view,record,list,
    RayFrame.send,RayFrame.send]
  simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (UnitaryClock.phases _ _),UnitaryClock.relative,Matrix.mul_assoc]

theorem actual (C : Model U) (x : X → ℂ) (a b : I → ℝ) (M : Operator (I → X × X))
    (t : ℝ) (W : Mat (X × X)) :
    outcome C x a b M t W =
      score (embed C) (localLaw C) M (list C x a) (list C x b) t W := by
  rw [outcome,underlying,underlying]
  rfl

end ClockNetwork.ShellSign
end

-- ClockShellSignStates.lean

/-!
The joint density matrix seen by a conserving reader is normalized and stationary, even when its frame mixes the chosen code with unused states of the same total energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}
variable {M : Operator (I → Y)} {W : Mat Y} {H : Y → ℝ}
open UnitaryClock (localLaw total)
variable {C : Model U} {a b : I → ℝ}

theorem under_frame (y : Allowed L W) {A : Mat Y} (p : ExchangeRead.Stationary L A) :
    ExchangeRead.Stationary L (changeBasis W A) := by
  have k : Commute (Epoch.law L) Wᴴ := by
    apply Epoch.diagonal_law
    intro i j h
    exact (Epoch.stationary y.2 _ _ (by simpa [Matrix.conjTranspose_apply] using h :
      W j i ≠ 0)).symm
  exact Epoch.stationary ((y.2.mul_right (Epoch.diagonal_law p)).mul_right k)

omit [Fintype Y] in
theorem grouped {A : I → Mat Y} (p : ∀ i, ExchangeRead.Stationary L (A i)) :
    ExchangeRead.Stationary (RayFrame.energy I L) (joint A) := by
  intro x y h
  rw [RayFrame.joint,prod_ne_zero_iff] at h
  exact sum_congr rfl fun i r => p i (x i) (y i) (h i r)

theorem state (C : Model U) (e : dot x x = 1) (a : I → ℝ) (t : ℝ)
    {W : Mat (X × X)} (h : Allowed (total C) W) :
    State (joint (inputs C x a t W)) ∧
    ExchangeRead.Stationary (RayFrame.energy I (total C)) (joint (inputs C x a t W)) := by
  constructor
  · rw [underlying]
    exact RayFrame.prepared (normal (UnitaryClock.encoded C) (prepared C e a))
      (UnitaryAverage.compose h.1 (UnitaryClock.shift _ _))
  apply grouped
  intro i
  have w : State (ray x) := ⟨ray_psd _,by rw [trace_ray,← dot_self,e]⟩
  exact under_frame h (UnitaryClock.physical C w (t+a i)).2.1

end ClockNetwork.ShellSign
end

-- ClockShellSignCriterion.lean

/-!
Two real calendars of independent preparations. A single conserved test works for every common origin and frame exactly when the logical vector lists differ on a permutation product.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}
variable {M : Operator (I → Y)} {W : Mat Y} {H : Y → ℝ}
open UnitaryClock (localLaw total)
variable {C : Model U} {a b : I → ℝ}

theorem detectable (C : Model U) (e : dot x x = 1) (a b : I → ℝ) :
    Detectable C x a b ↔ Beats (list C x a) (list C x b) := by
  rw [← exact_test (UnitaryClock.encoded C) (UnitaryClock.shell C) (prepared C e a)
    (prepared C e b) (localLaw C)]
  simp only [Detectable,Wins,actual]

theorem products (C : Model U) (e : dot x x = 1) (a b : I → ℝ) :
    Detectable C x a b ↔
      ∃ p, loopValue p (list C x a) ≠ loopValue p (list C x b) := by
  exact (detectable C e a b).trans (RayFrame.exact_test (prepared C e a) (prepared C e b))

theorem obstruction (e : dot x x = 1) (h : ¬Detectable C x a b) (t : ℝ)
    (M : Operator (I → X × X)) :
    ∃ W, Allowed (total C) W ∧ outcome C x a b M t W ≤ 1/2 := by
  rw [detectable C e,criterion (prepared C e a) (prepared C e b),not_not] at h
  obtain ⟨W,k,r⟩ := always (UnitaryClock.encoded C) (UnitaryClock.shell C) h (localLaw C) t M
  exact ⟨W,k,by rw [actual];exact r⟩

theorem advantage (e : dot x x = 1)
    (h : loopValue p (list C x a) ≠ loopValue p (list C x b)) :
    ∃ M, Fits M ∧ ∀ t W, BasisChange W → outcome C x a b M t W =
      1/2 + ‖loopValue p (list C x a) - loopValue p (list C x b)‖ / 4 := by
  have r := UnitaryClock.encoded C
  obtain ⟨M,k,w⟩ := RayFrame.advantage (p:=p) (normal r (prepared C e a))
    (normal r (prepared C e b)) (by rwa [loop r,loop r])
  simp only [loop r] at w
  refine ⟨M,k,fun t W u => ?_⟩
  rw [actual,score]
  exact w _ (UnitaryAverage.compose u (UnitaryClock.shift _ _))

end ClockNetwork.ShellSign
end

-- ClockShellSignInteger.lean

/-!
Apply the real calendar theorem to a specified list of integer dates and its negative. No internal orientation is conferred by the sampling convention.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}
variable {M : Operator (I → Y)} {W : Mat Y} {H : Y → ℝ}
open UnitaryClock (localLaw total)
variable {C : Model U} {a b : I → ℝ}
open SignWindow (sectionOf Direction)
variable {j : I → ℕ}

def dates (a : I → ℕ) (i : I) : ℝ := a i

def sign (C : Model U) (x : X → ℂ) (j : I → ℕ) :=
  Detectable C x (dates j) (-dates j)

def window (C : Model U) (x : X → ℂ) (m : ℕ) :=
  sign C x (fun i : Fin m => i.val)

omit [Fintype I] in
theorem positive (C : Model U) (x : X → ℂ) (j : I → ℕ) :
    list C x (dates j) = SignWindow.run U x ∘ j := by
  funext i
  rw [list,dates,(UnitaryClock.samples C _).1]
  rfl

omit [Fintype I] in
theorem negative (C : Model U) (x : X → ℂ) (j : I → ℕ) :
    list C x (-dates j) = SignWindow.run Uᴴ x ∘ j := by
  funext i
  rw [list,Pi.neg_apply,dates,(UnitaryClock.samples C _).2]
  rfl

theorem discrete (C : Model U) (e : dot x x = 1) (j : I → ℕ) :
    sign C x j ↔ Beats (SignWindow.run U x ∘ j) (SignWindow.run Uᴴ x ∘ j) := by
  rw [sign,detectable C e,positive,negative]

theorem integer (C : Model U) (e : dot x x = 1) (m : ℕ) :
    window C x m ↔ Direction U x m :=
  discrete C e _

theorem bad (e : dot x x = 1) (h : ¬sign C x j) (t : ℝ) (M : Operator (I → X × X)) :
    ∃ W, Allowed (total C) W ∧ outcome C x (dates j) (-dates j) M t W ≤ 1/2 :=
  obstruction e h t M

end ClockNetwork.ShellSign
end
