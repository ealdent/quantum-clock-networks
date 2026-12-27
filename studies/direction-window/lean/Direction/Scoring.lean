import Direction.Delays

-- ClockOddScorePorts.lean

/-!
Use the same three-port experiment in either tensor coordinates or list coordinates. The reindexing preserves effects, probabilities, projectors and the energy constraint.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

def pack (X : Type) : (Fin 3 → X) ≃ Three X where
  toFun a := ((a 0,a 1),a 2)
  invFun a := ![a.1.1,a.1.2,a.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv a := rfl

def link (X : Type) : Matrix (Fin 3 → X) (Three X) ℂ :=
  fun a b => if pack X a = b then 1 else 0

theorem iso (X : Type) [Fintype X] : Iso (link X) := by
  ext i j
  rw [Matrix.mul_apply]
  let q := fun z : Three X => star (if z=i then (1:ℂ) else 0) * (if z=j then 1 else 0)
  change (∑ z, q (pack X z)) = _
  rw [Equiv.sum_comp (pack X) q]
  simp [q,Matrix.one_apply,eq_comm]

theorem entry (A : Mat (Three X)) (i j : Fin 3 → X) :
    FrameShell.send (link X) A i j = A (pack X i) (pack X j) := by
  simp [FrameShell.send,Matrix.mul_apply,Matrix.conjTranspose_apply,link]

def bundle (A : Fin 3 → Mat X) := copies (A 0) (A 1) (A 2)

theorem joint_eq (A : Fin 3 → Mat X) :
    RayFrame.joint A = FrameShell.send (link X) (bundle A) := by
  ext i j
  rw [entry,RayFrame.joint,Fin.prod_univ_three]
  rfl

omit [Fintype Y] in
theorem off (F : Y → ℝ) {i j : Y} (h : i ≠ j) : Epoch.law F i j = 0 :=
  Matrix.diagonal_apply_ne _ h

theorem preserves (q : ∀ F, Commute (Epoch.law (CycleProbe.total F)) (mat T)) (F : X → ℝ) :
    Commute (Epoch.law (RayFrame.energy (Fin 3) F)) (mat (FrameShell.meter (link X) T)) := by
  have h : Epoch.law (RayFrame.energy (Fin 3) F) =
      FrameShell.send (link X) (Epoch.law (CycleProbe.total F)) := by
    ext i j
    rw [entry]
    by_cases t : i=j
    · subst j
      simp only [Epoch.law,Matrix.diagonal_apply_eq,RayFrame.energy,Fin.sum_univ_three]
      rfl
    rw [off _ t,off _ ((pack X).injective.ne t)]
  rw [FrameShell.meter,BinarySign.matrix,h,Commute,SemiconjBy,FrameShell.product (iso X),
    FrameShell.product (iso X),(q F).eq]

end ClockNetwork.OddScore
end

-- ClockOddScoreMirror.lean

/-!
For any two conjugate Gram matrices the optimal score depends only on the imaginary part of the triangle. This includes repeated offsets and vanishing overlaps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

def source (f : Fin 3 → X → ℂ) := bundle (fun i => ray (f i))
def edge (f : Fin 3 → X → ℂ) := loopValue OddPower.turn f
def points (z : ℂ) := 1/2 + |z.im|/Real.sqrt 3

theorem available (h : Normal f) (i : Fin 3) : State (ray (f i)) := by
  refine ⟨ray_psd _,?_⟩
  rw [trace_ray,← dot_self,h i]

theorem pair (e : Mirror f g) (i j : Fin 3) :
    (ray (f i)*ray (f j)).trace = (ray (g i)*ray (g j)).trace := by
  rw [LateSign.swap_trace,LateSign.swap_trace,e i j,e j i,dual,dual,mul_comm]

theorem phase (f : Fin 3 → X → ℂ) :
    CycleProbe.phase (ray (f 0)) (ray (f 1)) (ray (f 2)) = edge f := by
  rw [CycleProbe.phase,SpreadPair.trace_vectors,edge,loopValue,Fin.prod_univ_three,
    show OddPower.turn 0=2 by decide,show OddPower.turn 1=0 by decide,
    show OddPower.turn 2=1 by decide]
  change dot (f 0) (f 1) * dot (f 1) (f 2) * dot (f 2) (f 0) = _
  ring

theorem logical (h : Normal f) (b : Normal g) (e : Mirror f g) :
    CycleMaximum.Exact (source f) (source g) (points (edge f)) := by
  have p := FrameOrder.products (available h 0) (available h 1) (available h 2)
    (available b 0) (available b 1) (available b 2) (pair e 0 1) (pair e 1 2) (pair e 0 2)
  rw [phase f,phase g,show edge g = conj (edge f) from reflected e _,FrameOrder.imaginary_axis] at p
  exact p

theorem transfer (r : Iso E) (e : Mirror f g) : Mirror (record E f) (record E g) := by
  intro i j
  simp only [ShellSign.record,ShellSign.inner r,e i j]

theorem encode (r : Iso E) (h : Normal f) (b : Normal g) (e : Mirror f g) :
    CycleMaximum.Exact (source (record E f)) (source (record E g)) (points (edge f)) := by
  have p := logical (ShellSign.normal r h) (ShellSign.normal r b) (transfer r e)
  rwa [edge,ShellSign.loop r] at p

end ClockNetwork.OddScore
end

-- ClockOddScoreSharp.lean

/-!
Lift a sharp optimal triple test to the list coordinates used for physical stationary clocks. It works for every common basis, even if that basis mixes total energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

theorem ports (f : Fin 3 → X → ℂ) (U : Mat X) :
    RayFrame.joint (view f U) = FrameShell.send (link X)
      (changeBasis (ThreeSymmetry.parallel U) (source f)) := by
  rw [joint_eq,source,bundle,bundle,ThreeSymmetry.changes]
  rfl

theorem readout (T : Operator (Three X)) (f g : Fin 3 → X → ℂ) (U : Mat X) :
    RayFrame.chance (FrameShell.meter (link X) T) f g U = CycleMaximum.contest T (source f) (source g) U := by
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,ports,ports,
    FrameShell.correct (iso X),FrameShell.correct (iso X)]
  rfl

theorem compressed (M : Operator (Fin 3 → X)) (f g : Fin 3 → X → ℂ) (U : Mat X) :
    RayFrame.chance M f g U =
      CycleMaximum.contest (FrameShell.pull (link X) M) (source f) (source g) U := by
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,ports,ports,
    FrameShell.probability_eq,FrameShell.probability_eq]
  rfl

theorem sharp (r : Iso E) (h : Normal f) (b : Normal g) (e : Mirror f g) :
    ∃ M, Storage.Sharp M ∧ Fits M ∧ ∀ W, BasisChange W →
      RayFrame.chance M (ShellSign.record E f) (ShellSign.record E g) W = points (edge f) := by
  obtain ⟨T,k,u,j⟩ := (encode r h b e).1
  have a := FrameShell.sharp (iso Y) k
  exact ⟨_,a,⟨Storage.yes_effect a,preserves u⟩,fun W w => (readout _ _ _ _).trans (j W w)⟩

end ClockNetwork.OddScore
end

-- ClockOddScoreAdverse.lean

/-!
Compress any laboratory effect to the encoded subspace. Extend the adverse logical basis to a conserving laboratory unitary acting trivially on the complement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

theorem extension (r : Iso E) (f : Fin 3 → X → ℂ) (V : Mat X) :
    changeBasis (ThreeSymmetry.parallel (FrameShell.extension E V))
      (source (record E f)) =
    FrameShell.send (FrameShell.triple E) (changeBasis (ThreeSymmetry.parallel V) (source f)) := by
  simp only [source,bundle,ThreeSymmetry.changes,FrameShell.three,ShellSign.record,
    ← ShellSign.projector,FrameShell.on_image r]

theorem compare (r : Iso E) (f g : Fin 3 → X → ℂ) (V : Mat X) (M : Operator (Fin 3 → Y)) :
    RayFrame.chance M (record E f) (record E g) (FrameShell.extension E V) =
    CycleMaximum.contest (FrameShell.pull (FrameShell.triple E) (FrameShell.pull (link Y) M))
      (source f) (source g) V := by
  rw [compressed,CycleMaximum.contest,extension r,extension r,FrameShell.probability_eq,
    FrameShell.probability_eq]
  rfl

theorem adverse {L : Y → ℝ} (r : Iso E) (w : FrameShell.Shell E L a)
    (h : Normal f) (b : Normal g) (e : Mirror f g) {N : Operator (Fin 3 → Y)} (t : Effect N) :
    ∃ W, Allowed L W ∧ RayFrame.chance N (record E f) (record E g) W ≤ points (edge f) := by
  have p := FrameShell.valid (FrameShell.isometry r) (FrameShell.valid (iso Y) t)
  obtain ⟨V,v,z⟩ := (logical h b e).2 _ p
  exact ⟨_,⟨FrameShell.extended r v,FrameShell.law w V⟩,by rw [compare r];exact z⟩

end ClockNetwork.OddScore
end

-- ClockOddScoreOptimum.lean

/-!
Exact equal-prior minimax value on three independent stationary pairs. At every common starting date an energy-preserving basis can enforce the bound, including against unrestricted effects.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

def Optimal (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (s : ℝ) :=
  (∃ M, Storage.Sharp M ∧ Fits M ∧ ∀ t W, BasisChange W →
    ShellSign.outcome C x d (-d) M t W = s) ∧
  ∀ M, Effect M → ∀ t, ∃ W, Allowed (UnitaryClock.total C) W ∧
    ShellSign.outcome C x d (-d) M t W ≤ s

def score (C : Model U) (x : X → ℂ) (u v t : ℝ) :=
  points (triangle (OddLag.weight C x) C.F u v t)

theorem mirror (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) :
    Mirror (ShellSign.list C x d) (ShellSign.list C x (-d)) := by
  intro i j
  rw [OddLag.dates,OddLag.dates,Pi.neg_apply,Pi.neg_apply,neg_sub_neg,← neg_sub,OddLag.negative]

theorem optimum (C : Model U) (e : dot x x = 1) (d : Fin 3 → ℝ) :
    Optimal C x d (points (edge (ShellSign.list C x d))) := by
  have r := UnitaryClock.encoded C
  have h := ShellSign.prepared C e d
  have b := ShellSign.prepared C e (-d)
  have w := mirror C x d
  constructor
  · obtain ⟨M,k,y,z⟩ := sharp r h b w
    refine ⟨M,k,y,fun t W u => ?_⟩
    rw [ShellSign.actual,ShellSign.score]
    exact z _ (UnitaryAverage.compose u (UnitaryClock.shift _ _))
  intro M p t
  obtain ⟨W,q,j⟩ := adverse r (UnitaryClock.shell C) h b w p
  obtain ⟨l,a⟩ := ShellSign.remove q (UnitaryClock.localLaw C) t
  exact ⟨_,l,by rw [ShellSign.actual,ShellSign.score,a];exact j⟩

theorem physical (C : Model U) (e : dot x x = 1) (u v t : ℝ) :
    Optimal C x (dates (three u v) t) (score C x u v t) := by
  rw [score,← OddPower.triple]
  exact optimum C e _

end ClockNetwork.OddScore
end
