import Direction.Repeated



/-!
The sum of one common one-port operator over all ports, for an arbitrary complex matrix. A test conserves when it is an effect commuting with every such sum. On real diagonal matrices the sum is the additive energy of `RayFrame.Fits`, so the new condition implies the old one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LocalEnergy
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {H : Mat X} {p : Equiv.Perm Y} {M : Operator (Y → X)} {a : ℂ}

def total (Y : Type) [Fintype Y] (H : Mat X) : Mat (Y → X) :=
  ∑ i, joint (fun k => if k = i then H else 1)

def Conserves (M : Operator (Y → X)) :=
  Effect M ∧ ∀ H : Mat X, Commute (total Y H) (mat M)

omit [Fintype X] in
theorem diagonal (Y : Type) [Fintype Y] (F : X → ℝ) :
    total Y (Epoch.law F) = Epoch.law (energy Y F) := by
  ext x y
  rw [total,Matrix.sum_apply]
  by_cases e : x = y
  · subst y
    simp only [joint,Epoch.law,energy,Matrix.diagonal_apply_eq,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [prod_eq_single i]
    · simp
    · intro k _ n
      simp [n]
    · simp
  obtain ⟨j,n⟩ := Function.ne_iff.mp e
  rw [OddScore.off _ e]
  refine sum_eq_zero fun i _ => prod_eq_zero (mem_univ j) ?_
  dsimp only
  split
  · exact OddScore.off _ n
  · exact Matrix.one_apply_ne n

theorem Conserves.fits (h : Conserves M) : Fits M :=
  ⟨h.1,fun F => diagonal Y F ▸ h.2 (Epoch.law F)⟩

theorem Conserves.complement (h : Conserves M) : Conserves (1-M) :=
  ⟨Abstain.complement h.1,fun H => OddMeter.negative (h.2 H)⟩

end ClockNetwork.LocalEnergy
end



/-!
A port permutation moves the one-port factors of a product operator. It therefore commutes with every common one-port operator applied to all ports, and with the sum of any common one-port operator, diagonal or not.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LocalEnergy
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {H : Mat X} {p : Equiv.Perm Y} {M : Operator (Y → X)} {a : ℂ}

theorem slide (B : Y → Mat X) (p : Equiv.Perm Y) :
    shuffle X p * joint B = joint (fun i => B (p.symm i)) * shuffle X p := by
  ext x y
  have h : y = (fun z : Y → X => z ∘ p) (y ∘ p.symm) := by
    funext i
    simp
  have q : Function.Injective (fun z : Y → X => z ∘ p) := fun u v e => by
    funext i
    simpa using congrFun e (p.symm i)
  rw [RayFrame.shuffle,UnitaryAverage.row]
  conv_rhs => rw [h]
  rw [UnitaryAverage.column q]
  have e := Equiv.prod_comp p (fun i => B (p.symm i) (x i) (y (p.symm i)))
  simpa [joint] using e

theorem collective (A : Mat X) (p : Equiv.Perm Y) :
    Commute (shuffle X p) (PortAverage.power Y A) :=
  slide (fun _ => A) p

theorem exchange (H : Mat X) (p : Equiv.Perm Y) : Commute (total Y H) (shuffle X p) := by
  symm
  rw [Commute,SemiconjBy,total,mul_sum,sum_mul]
  refine Fintype.sum_equiv p _ _ fun i => ?_
  rw [slide]
  congr 2
  funext k
  rw [Equiv.symm_apply_eq]

end ClockNetwork.LocalEnergy
end



/-!
The sum acts on a product vector one port at a time. It is the derivative at the identity of a common change of basis, so an operator fixed by every common unitary commutes with every such sum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LocalEnergy
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed)
open PortAverage (power group)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {H : Mat X} {p : Equiv.Perm Y} {M : Operator (Y → X)} {a : ℂ}
local instance (priority := 2000) (Y X : Type) : DecidableEq (Y → X) :=
  fun i j => Classical.propDecidable (i=j)

theorem acts (H : Mat X) (f : Y → X → ℂ) :
    total Y H *ᵥ tensor f = ∑ i, tensor (fun k => if k = i then H *ᵥ f k else f k) := by
  rw [total,Matrix.sum_mulVec]
  refine sum_congr rfl fun i _ => ?_
  funext x
  simp only [joint,tensor,Matrix.mulVec,dotProduct,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k y => (if k = i then H else 1) (x k) y * f k y)]
  refine prod_congr rfl fun k _ => ?_
  split
  · rfl
  · exact congrFun (Matrix.one_mulVec (f k)) (x k)

omit [Fintype X] in
theorem slope (H : Mat X) (x y : Y → X) :
    HasDerivAt (fun c : ℂ => power Y (1 + c • H) x y) (total Y H x y) 0 := by
  have h (i : Y) : HasDerivAt (fun c : ℂ => (1 + c • H) (x i) (y i)) (H (x i) (y i)) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).mul_const (H (x i) (y i))).const_add
      ((1 : Mat X) (x i) (y i))
  have e := HasDerivAt.finset_prod (u := univ) (fun i _ => h i)
  rw [total,Matrix.sum_apply]
  convert e using 1
  · funext c
    simp [power,joint]
  refine sum_congr rfl fun i _ => ?_
  rw [joint,← prod_erase_mul univ _ (mem_univ i),if_pos rfl,smul_eq_mul]
  congr 1
  refine prod_congr rfl fun k m => ?_
  rw [if_neg (ne_of_mem_erase m)]
  simp

theorem invariant {R : Mat (Y → X)} (h : Fixed (group X Y) R) (H : Mat X) :
    Commute (total Y H) R := by
  ext x y
  have l := HasDerivAt.fun_sum (u:=univ) fun z _ => (slope H x z).mul_const (R z y)
  have r := HasDerivAt.fun_sum (u:=univ) fun z _ => (slope H z y).const_mul (R x z)
  have e (c : ℂ) := congrFun (congrFun (PortAverage.linear h (1 + c • H)).eq x) y
  simp only [Matrix.mul_apply] at e
  exact ((funext e : _ = _) ▸ l).unique r

end ClockNetwork.LocalEnergy
end



/-!
Average an arbitrary effect over common changes of basis. The average is a conserving effect with constant performance, and it keeps every guarantee of the original effect for every pair of lists.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LocalEnergy
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed)
open PortAverage (power group)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {H : Mat X} {p : Equiv.Perm Y} {M : Operator (Y → X)} {a : ℂ}
local instance (priority := 2000) (Y X : Type) : DecidableEq (Y → X) :=
  fun i j => Classical.propDecidable (i=j)

theorem average {T : Operator (Y → X)} (m : Effect T) :
    ∃ M, Conserves M ∧ ∀ (f g : Y → X → ℂ) (U : Mat X), BasisChange U →
      RayFrame.chance M f g U = RayFrame.chance M f g 1 ∧
      ∀ c : ℝ, (∀ V, BasisChange V → c ≤ RayFrame.chance T f g V) →
        c ≤ RayFrame.chance M f g U := by
  have a := PortAverage.actions X Y
  obtain ⟨B,b,q⟩ := UnitaryAverage.exists_fixed a (mat T)
  have s : B.IsHermitian := ParityRead.hermitian (BatchRead.positive m).1 b
  have v := CycleMaximum.allowed a b m
  refine ⟨op B,⟨⟨BinarySign.symmetric s,fun u => ?_,fun u => ?_⟩,fun H => ?_⟩,
    fun f g U k => ⟨?_,fun c h => ?_⟩⟩
  · have n := (v (ray u) (ray_psd u)).1
    rw [← prob_ray]
    change 0 ≤ (mat (op B) * ray u).trace.re
    rwa [BinarySign.matrix]
  · have n := (v (ray u) (ray_psd u)).2
    rw [trace_ray,Complex.ofReal_re] at n
    rw [← prob_ray]
    change (mat (op B) * ray u).trace.re ≤ _
    rwa [BinarySign.matrix]
  · rw [BinarySign.matrix]
    exact invariant q H
  · rw [PortAverage.expression,PortAverage.expression]
    change (1 + (mat (op B) * _).trace.re)/2 = (1 + (mat (op B) * _).trace.re)/2
    rw [BinarySign.matrix,UnitaryAverage.unchanged q a ⟨U,k,rfl⟩,
      UnitaryAverage.unchanged q a ⟨1,UnitaryAverage.identity X,rfl⟩]
  have n : 2*c-1 ≤ probability (op (changeBasis (power Y U) (PortAverage.contrast f g))) B := by
    apply UnitaryAverage.guarantee b
    rintro _ ⟨V,w,rfl⟩
    have l := h (Vᴴ*U) (UnitaryAverage.compose (CycleMaximum.dual w) k)
    have e : changeBasis ((power Y V)ᴴ * power Y U) (PortAverage.contrast f g) =
        changeBasis (power Y V)ᴴ (changeBasis (power Y U) (PortAverage.contrast f g)) := by
      simp only [changeBasis,Matrix.conjTranspose_mul,mul_assoc]
    rw [PortAverage.expression,PortAverage.mult,PortAverage.adjoint,e] at l
    rw [CycleMaximum.testValue,CycleMaximum.exchange]
    change c ≤ (1 + (mat T * _).trace.re)/2 at l
    linarith
  rw [PortAverage.expression,CycleMaximum.testValue,Matrix.trace_mul_comm,
    ← CycleMaximum.testValue]
  linarith

end ClockNetwork.LocalEnergy
end



/-!
The interference and rotation tests are built from port permutations, so they conserve. The yes-or-no criterion and the exact one-cycle values hold under the stronger conservation, and every optimum stated with `RayFrame.Fits` lifts to it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LocalEnergy
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange)
open CycleProbe (omega)
open FiveDates (sector)
open SparseCycle (amplitude Isolated)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {H : Mat X} {p : Equiv.Perm Y} {M T : Operator (Y → X)} {a : ℂ}
variable {f g : Y → X → ℂ}
local instance (priority := 2000) (Y X : Type) : DecidableEq (Y → X) :=
  fun i j => Classical.propDecidable (i=j)

theorem pointer (p : Equiv.Perm Y) (e : Complex.normSq a = 1) :
    Conserves (detector (shuffle X p) a) := by
  refine ⟨legal (moves X p) e,fun H => ?_⟩
  have h := exchange H p
  have k : Commute (total Y H) (shuffle X p)ᴴ := by
    rw [RepeatDate.inverse]
    exact exchange H p⁻¹
  rw [detector,BinarySign.matrix,Matrix.conjTranspose_smul]
  exact ((Commute.one_right _).smul_right ((2:ℂ)⁻¹)).add_right
    (((h.smul_right a).add_right (k.smul_right (star a))).smul_right ((4:ℂ)⁻¹))

theorem cycle (h : p*p*p=1) {z : ℂ} (r : CycleProbe.Root z) :
    Conserves (op (sector (shuffle X p) z)) := by
  refine ⟨FiveDates.nonnegative (FiveDates.third X (fun i => DFunLike.congr_fun h i)) r,
    fun H => ?_⟩
  rw [BinarySign.matrix]
  exact FiveDates.conserved (exchange H p) _

theorem criterion (u : Normal f) (v : Normal g) :
    (∃ M, Conserves M ∧ ∀ U, BasisChange U → 1/2 < chance M f g U) ↔ ¬ Same f g := by
  constructor
  · rintro ⟨M,m,w⟩
    exact (RayFrame.criterion u v).mp ⟨M,m.fits,w⟩
  intro h
  obtain ⟨p,e⟩ := (exact_test u v).mp ((RayFrame.criterion u v).mpr h)
  have n := sub_ne_zero.mpr e
  have one : Complex.normSq (RayFrame.normalize (conj (loopValue p f - loopValue p g))) = 1 :=
    normalized (by
      intro z
      apply n
      simpa only [starRingEnd_self_apply,map_zero] using congrArg (starRingEnd ℂ) z)
  refine ⟨_,pointer p one,fun U k => ?_⟩
  rw [offset u v k,peak n,Complex.ofReal_re]
  exact lt_add_of_pos_right _ (div_pos (norm_pos_iff.mpr n) (by norm_num))

theorem beats (u : Normal f) (v : Normal g) :
    Beats f g ↔ ∃ M, Conserves M ∧ ∀ U, BasisChange U → 1/2 < chance M f g U :=
  (RayFrame.criterion u v).trans (criterion u v).symm

def Best (f g : Y → X → ℂ) (w : ℝ) : Prop :=
  (∃ M, Conserves M ∧ ∀ U, BasisChange U → chance M f g U = w) ∧
  ∀ M, Effect M → ∃ U, BasisChange U ∧ chance M f g U ≤ w

theorem Best.weaken {w : ℝ} (h : Best f g w) : SparseCycle.Best f g w :=
  ⟨h.1.imp fun _ m => ⟨m.1.fits,m.2⟩,h.2⟩

theorem promote {w : ℝ} (h : SparseCycle.Best f g w) : Best f g w := by
  obtain ⟨⟨T,t,e⟩,u⟩ := h
  obtain ⟨M,c,s⟩ := average t.1
  obtain ⟨V,l,y⟩ := u M c.1
  refine ⟨⟨M,c,fun U k => le_antisymm ?_ ((s f g U k).2 w fun V l => (e V l).ge)⟩,u⟩
  rw [(s f g U k).1,← (s f g V l).1]
  exact y

theorem orient {b c : ℝ} (u : Normal f) (v : Normal g) (h : Conserves T)
    (s : ∀ U, BasisChange U → chance T f g U = 1/2 + b/c) :
    ∃ M, Conserves M ∧ ∀ U, BasisChange U → chance M f g U = 1/2 + |b|/c := by
  rcases le_total 0 b with y|y
  · exact ⟨T,h,fun U k => by rw [abs_of_nonneg y,s U k]⟩
  refine ⟨1-T,h.complement,fun U k => ?_⟩
  have e : chance (1-T) f g U = 1 - chance T f g U := by
    unfold RayFrame.chance RayFrame.rate RayFrame.read
    rw [Epoch.other (prepared u k),Epoch.other (prepared v k)]
    ring
  rw [e,s U k,abs_of_nonpos y]
  ring

theorem interference (u : Normal f) (v : Normal g) (k : Mirror f g) (p : Equiv.Perm Y) :
    ∃ M, Conserves M ∧ ∀ U, BasisChange U → chance M f g U = 1/2 + amplitude f p / 2 := by
  apply orient (b:=(loopValue p f).im) u v (pointer p (a:=-Complex.I) (by simp))
  intro U h
  rw [offset u v h,reflected k]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.sub_im,Complex.conj_im]
  ring

theorem rotation (u : Normal f) (v : Normal g) (k : Mirror f g) (h : p*p*p=1) :
    ∃ M, Conserves M ∧ ∀ U, BasisChange U →
      chance M f g U = 1/2 + amplitude f p / Real.sqrt 3 := by
  have e := FiveDates.third X (p:=p) (fun i => DFunLike.congr_fun h i)
  apply orient (b:=(loopValue p f).im) u v (cycle h CycleProbe.other)
  intro U w
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,combine,combine,prob_ray,prob_ray,
    FiveDates.response e,FiveDates.response e,tensor_weight (still u w),tensor_weight (still v w),
    FiveDates.phase,FiveDates.phase,overlap,overlap,RayFrame.invariant w,RayFrame.invariant w,
    reflected k]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,omega]
  have l := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  field_simp
  linear_combination 2 * (loopValue p f).im * l

theorem third (u : Normal f) (v : Normal g) (k : Mirror f g)
    (y : Isolated f p) (h : p*p*p=1) :
    Best f g (1/2+amplitude f p/Real.sqrt 3) :=
  ⟨rotation u v k h,(SparseCycle.third u v k y h).2⟩

theorem fourth (u : Normal f) (v : Normal g) (k : Mirror f g)
    (y : Isolated f p) (h : p*p*p*p=1) :
    Best f g (1/2+amplitude f p/2) :=
  ⟨interference u v k p,(SparseCycle.fourth u v k y h).2⟩

end ClockNetwork.LocalEnergy
end



/-!
Three ports. The exact three-input value, the endpoint and midpoint triple of a delayed orbit, and the triple 0, t, 2t of a clock with the full delay are attained by a test conserving every sum of a common one-port operator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LocalEnergy
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange)
open SignWindow (Orbit)
open LastWindow (Delayed)
open OddScore (edge points)
open scoped ComplexConjugate Matrix
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 3 → X → ℂ} {f g : ℕ → X → ℂ} {d t : ℕ}

theorem window (u : Orbit f) (v : Orbit g) (n : ℕ) :
    SignWindow.Window f g n ↔ ∃ M, Conserves M ∧ ∀ U, BasisChange U →
      1/2 < RayFrame.chance M (SignWindow.sectionOf f n) (SignWindow.sectionOf g n) U :=
  beats (SignWindow.cut u n) (SignWindow.cut v n)

theorem triple (u : Normal F) (v : Normal G) (k : Mirror F G) :
    Best F G (points (edge F)) := by
  have h : OddPower.turn * OddPower.turn * OddPower.turn = 1 := by
    ext i
    fin_cases i <;> rfl
  refine ⟨rotation u v k h,fun M m => ?_⟩
  obtain ⟨V,a,b⟩ := (OddScore.logical u v k).2 _ (FrameShell.valid (OddScore.iso X) m)
  exact ⟨V,a,by rw [OddScore.compressed];exact b⟩

theorem dates (u : Orbit f) (v : Orbit g) (k : Mirror f g) (i j l : ℕ) :
    Best (f ∘ ![i,j,l]) (g ∘ ![i,j,l]) (LastSignal.success f i j l) := by
  have e : edge (f ∘ ![i,j,l]) = LastSignal.mark f i j l :=
    (OddScore.phase _).symm.trans (LastSignal.phase f i j l)
  have h := triple (F:=f ∘ ![i,j,l]) (G:=g ∘ ![i,j,l]) (fun _ => u.normal _)
    (fun _ => v.normal _) (fun _ _ => k _ _)
  rwa [e] at h

theorem endpoint (u : Orbit f) (v : Orbit g) (k : Mirror f g)
    (h : Fintype.card X ≤ t+1) (p : 0 < t) (q : Delayed f g t) :
    let s := 1/2 + |(LateSign.triangle f t t).im|/Real.sqrt 3
    1/2 < s ∧ Best (f ∘ ![0,t,2*t]) (g ∘ ![0,t,2*t]) s := by
  have j := ((LastWindow.classification u v k h p).mp q).2
  have e := LastSignal.center u 0 t
  rw [zero_add,zero_add] at e
  refine ⟨lt_add_of_pos_right _ (div_pos (abs_pos.mpr j) (by positivity)),?_⟩
  have b := dates u v k 0 t (2*t)
  rwa [LastSignal.success,e] at b

theorem clock (h : BasisChange U) (e : dot x x = 1) (d₀ : Fintype.card X = d) (p : 2 ≤ d)
    (q : ∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m) :
    let t := d-1
    let f := SignWindow.run U x
    let g := SignWindow.run Uᴴ x
    let s := 1/2 + |(LateSign.triangle f t t).im|/Real.sqrt 3
    1/2 < s ∧ Best (f ∘ ![0,t,2*t]) (g ∘ ![0,t,2*t]) s := by
  have b := SignWindow.clock h e
  have a := SignWindow.opposite h e
  have l := (LastWindow.cutoff b a (t:=d-1)).mpr (by rw [show 2*(d-1)+1=2*d-1 by omega];exact q)
  exact endpoint b a (SignWindow.mirror h e) (by omega) (by omega) l

end ClockNetwork.LocalEnergy
end



/-!
A repeated port. The signed permutation sum commutes with every sum of a common one-port operator, so the fixed projection conserves and the exact value is attained under the stronger conservation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LocalEnergy
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange)
open RepeatDate (Rule Pattern price oriented)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {F G : I → X → ℂ} {c : ℝ} {h d : Equiv.Perm I → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)

theorem signed (a : Rule h d) (X : Type) [Fintype X] : Conserves (RepeatDate.test X h) := by
  refine ⟨(RepeatDate.allowed a X).1,fun H => ?_⟩
  have b : Commute (total I H) (RepeatDate.signed X h) :=
    (Commute.sum_right _ _ _ fun p _ => (exchange H p).smul_right _).smul_right _
  rw [RepeatDate.test,BinarySign.matrix]
  exact ((b.mul_right b).add_right b).smul_right _

theorem optimum (a : Rule h d) (b : Pattern F G h c) (u : Normal F) (v : Normal G) :
    Best F G (price c) := by
  refine ⟨?_,(RepeatDate.optimum a b u v).2⟩
  rw [price,← abs_of_nonneg (Real.sqrt_nonneg 2),← abs_mul]
  exact orient u v (signed a X) (fun _ => RepeatDate.constant a b)

end ClockNetwork.LocalEnergy
end



/-!
Four inputs. One doubled port in any position, and four distinct dates of a clock with the full delay.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LocalEnergy
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange)
open RepeatDate (price oriented)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {F G : Fin 4 → X → ℂ} {σ : Equiv.Perm (Fin 4)}
variable {U : Mat X} {x : X → ℂ} {r : Fin 4 → ℕ} {d s : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) :=
  fun i j => Classical.propDecidable (i=j)

theorem copies (k : Mirror F G) (u : Normal F) (v : Normal G) (e : F (σ 0)=F (σ 1)) :
    Best F G (price (oriented (F ∘ σ)).im) := by
  have m : Mirror (F ∘ σ) (G ∘ σ) := fun i j => k _ _
  exact optimum (RepeatDate.certificate.relabel (MulAut.conj σ).symm)
    (RepeatDate.overlap m (fun _ => u _) e).relabel u v

theorem four (u : BasisChange U) (e : dot x x = 1) (d₀ : Fintype.card X = d) (p : 2 ≤ d)
    (q : ∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m) (h : FourDates.Inside r s (d-1)) :
    let f := SignWindow.run U x
    let g := SignWindow.run Uᴴ x
    Best (f ∘ r) (g ∘ r) (FourDates.prediction f r s (d-1)) :=
  promote (FourDates.clock u e d₀ p q h).1

end ClockNetwork.LocalEnergy
end



/-!
Five distinct dates. The sequential rotation test conserves every sum of a common one-port operator, and it attains the five-date score at any legal interior offset.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LocalEnergy
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange)
open FiveDates (Sparse list plan score Dominates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {r s : Fin 5 → X → ℂ} {d j : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)

theorem sequel (X : Type) [Fintype X] : Conserves (FiveDates.test X) := by
  refine ⟨(FiveDates.allowed X).1,fun H => ?_⟩
  rw [FiveDates.test,BinarySign.matrix]
  exact FiveDates.lawful (exchange H _) (exchange H _)

theorem reader (u : Normal r) (v : Normal s) (k : Mirror r s) (p : Sparse r) :
    ∃ M, Conserves M ∧ ∀ U, BasisChange U →
      RayFrame.chance M r s U = 1/2 + |FiveDates.signed r|/Real.sqrt 3 := by
  rcases le_total 0 (FiveDates.signed r) with h|h
  · refine ⟨_,sequel X,fun _ e => ?_⟩
    rw [FiveDates.constant u v k p e,abs_of_nonneg h]
  refine ⟨1-FiveDates.test X,(sequel X).complement,fun _ e => ?_⟩
  rw [FiveDates.reverse u v e,FiveDates.constant u v k p e,abs_of_nonpos h]
  ring

theorem five (h : BasisChange U) (e : dot x x = 1) (d₀ : Fintype.card X = d) (p : 3 ≤ d)
    (q : ∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m) (w : 0 < j) (y : j < d-1) :
    let t := d-1
    let f := SignWindow.run U x
    let g := SignWindow.run Uᴴ x
    (Function.Injective (plan t j) ∧ ∀ i, plan t j i ≤ 2*t) ∧ Dominates f t ∧
      ∃ M, Conserves M ∧ ∀ V, BasisChange V →
        RayFrame.chance M (list f t j) (list g t j) V = score f t := by
  have u := SignWindow.clock h e
  have a := (LastWindow.threshold h e d₀ (by omega)).mp q
  have z := FiveDates.clock h e d₀ p q w y
  refine ⟨z.1,z.2.1,?_⟩
  obtain ⟨n,b⟩ := Nat.exists_eq_succ_of_ne_zero (show d-1 ≠ 0 by omega)
  rw [b] at a y ⊢
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model u (by omega) a.1
  rw [← FiveDates.formula c w (by omega)]
  exact reader (FiveDates.normal u _ _) (FiveDates.normal (SignWindow.opposite h e) _ _)
    (FiveDates.mirror (SignWindow.mirror h e) _ _) (FiveDates.sparse u a.1 w (by omega))

end ClockNetwork.LocalEnergy
end
