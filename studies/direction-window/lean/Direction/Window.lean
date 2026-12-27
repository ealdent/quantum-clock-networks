import Direction.Orbits

-- ClockSignWindowOrbit.lean

/-!
An ordered pure clock is a sequence with shift-invariant inner products. This admits arbitrary consecutive orthogonality and is automatically satisfied by an orbit of any fixed unitary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}

structure Orbit (f : ℕ → X → ℂ) : Prop where
  normal : Normal f
  shift : ∀ k i j, dot (f (k+i)) (f (k+j)) = dot (f i) (f j)

def sectionOf (f : ℕ → X → ℂ) (n : ℕ) (i : Fin n) := f i.val
def lag (f : ℕ → X → ℂ) (l : ℕ) := dot (f 0) (f l)
def Window (f g : ℕ → X → ℂ) (n : ℕ) := Beats (sectionOf f n) (sectionOf g n)

theorem cut (u : Orbit f) (n : ℕ) : Normal (sectionOf f n) :=
  fun i => u.normal i.val

theorem stationary (u : Orbit f) (i l : ℕ) :
    dot (f i) (f (i+l)) = lag f l := by
  simpa [lag] using u.shift i 0 l

theorem move (u : Orbit f) (n k : ℕ) :
    ∃ U : Mat X, BasisChange U ∧ ∀ i : Fin n, U *ᵥ (f i.val) = f (k+i.val) := by
  apply (gram (f:=sectionOf f n) (g:=fun i => f (k+i.val))).mpr
  exact fun i j => (u.shift _ _ _).symm

theorem unitary (h : ∀ i, f (i+1) = U *ᵥ f i) (b : BasisChange U)
    (z : dot (f 0) (f 0) = 1) : Orbit f := by
  have e : ∀ k i j, dot (f (k+i)) (f (k+j)) = dot (f i) (f j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i j
      rw [Nat.succ_add,Nat.succ_add,h,h,preserve b,ih]
  exact ⟨fun i => by simpa using (e i 0 0).trans z,e⟩

theorem frame (u : Orbit f) (h : BasisChange U) :
    Orbit (fun k => U *ᵥ f k) :=
  ⟨still u.normal h,fun k i j => by rw [preserve h,preserve h,u.shift]⟩

end ClockNetwork.SignWindow
end

-- ClockSignWindowSpan.lean

/-!
Any vector invisible to the last d readings is invisible to the next one. Shift one linear dependence so its final nonzero coefficient lands exactly at that next reading.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}

theorem dependence (f : ℕ → X → ℂ) (b : Fintype.card X ≤ d) :
    ∃ z : Fin (d+1) → ℂ, (∑ i, z i • f i.val) = 0 ∧
      ∃ i, z i ≠ 0 ∧ ∀ j, z j ≠ 0 → j.val ≤ i.val := by
  have p : ¬ LinearIndependent ℂ (sectionOf f (d+1)) := by
    intro e
    have q := e.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_pi] at q
    omega
  obtain ⟨z,a,k,h⟩ := Fintype.not_linearIndependent_iff.mp p
  obtain ⟨i,v,m⟩ := exists_max_image (univ.filter (fun j => z j ≠ 0)) Fin.val
    ⟨k,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨z,a,i,(mem_filter.mp v).2,fun j q => m _ (mem_filter.mpr ⟨mem_univ _,q⟩)⟩

theorem combine {m : ℕ} {z : Fin m → ℂ} {v : Fin m → X → ℂ}
    (e : (∑ i, z i • v i) = 0) (x : X → ℂ) :
    ∑ i, z i * dot x (v i) = 0 := by
  have g := congrArg (dot x) e
  simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,Pi.zero_apply,
    mul_zero,sum_const_zero] at g
  rw [sum_comm] at g
  refine Eq.trans ?_ g
  exact sum_congr rfl fun i _ => by
    rw [dot,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem past (u : Orbit f) (b : Fintype.card X ≤ d) (p : d ≤ n)
    (e : ∀ i, i < n → n ≤ i+d → dot x (f i) = 0) : dot x (f n) = 0 := by
  obtain ⟨z,a,i,h,w⟩ := dependence f b
  obtain ⟨U,_,q⟩ := move u (d+1) (n-i.val)
  have g := congrArg (fun y => U *ᵥ y) a
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,q,Matrix.mulVec_zero] at g
  have k := combine g x
  rw [sum_eq_single i] at k
  · rw [Nat.sub_add_cancel (by omega)] at k
    exact (mul_eq_zero.mp k).resolve_left h
  · intro j _ r
    by_cases t : z j = 0
    · rw [t,zero_mul]
    have v := w _ t
    have ne : j.val ≠ i.val := fun o => r (Fin.ext o)
    rw [e _ (by omega) (by omega),mul_zero]
  · simp

end ClockNetwork.SignWindow
end

-- ClockSignWindowPropagate.lean

/-!
Gluing overlapping windows. Local phase compatibility at distances at most d already forces one unitary matching the infinite list of rays.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

def Agrees (f g : ℕ → X → ℂ) (c : ℕ → ℂ) (i j : ℕ) :=
  dot (f i) (f j) = conj (c i) * c j * dot (g i) (g j)

def Strip (d : ℕ) (f g : ℕ → X → ℂ) (c : ℕ → ℂ) :=
  (∀ i, Complex.normSq (c i) = 1) ∧
  ∀ i j, i ≤ j → j ≤ i+d → Agrees f g c i j

theorem phased : Agrees f g c i j ↔
    dot (f i) (f j) = dot (c i • g i) (c j • g j) := by
  rw [dot_scale_l,dot_scale_r,← mul_assoc,Agrees]

theorem other (h : Agrees f g c i j) : Agrees f g c j i := by
  rw [phased,← dual,phased.mp h,dual]

theorem begin_frame (h : Strip d f g c) :
    ∃ U, BasisChange U ∧ ∀ i < d, U *ᵥ f i = c i • g i := by
  have a : ∀ i j : Fin d, dot (f i.val) (f j.val) =
      dot (c i.val • g i.val) (c j.val • g j.val) := by
    intro i j
    apply phased.mp
    rcases le_total i.val j.val with t|t
    · exact h.2 _ _ t (by omega)
    exact other (h.2 _ _ t (by omega))
  obtain ⟨V,u,z⟩ := (gram (f:=sectionOf f d)
    (g:=fun i => c i.val • g i.val)).mpr a
  exact ⟨V,u,fun i l => z ⟨i,l⟩⟩

theorem advance (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (h : Strip d f g c) (e : BasisChange U) (p : d ≤ n)
    (a : ∀ i < n, U *ᵥ f i = c i • g i) :
    U *ᵥ f n = c n • g n := by
  let y := U *ᵥ f n - c n • g n
  have z (i : ℕ) (l : i < n) (k : n ≤ i+d) : dot y (U *ᵥ f i) = 0 := by
    rw [← dual]
    have m := phased.mp (h.2 i n l.le k)
    unfold y
    rw [dot_sub_r,preserve e,m,a i l,sub_self,map_zero]
  have r := past (frame u e) b p z
  have t : dot y (g n) = 0 := by
    apply past v b p
    intro i l k
    have m := z i l k
    have ne : c i ≠ 0 := fun q => by simpa [q] using h.1 i
    rw [a i l,dot_scale_r] at m
    exact (mul_eq_zero.mp m).resolve_left ne
  have w : dot y y = 0 := by
    change dot y (U *ᵥ f n - c n • g n) = _
    rw [dot_sub_r,r,dot_scale_r,t,mul_zero,sub_zero]
  rw [dot_self,Complex.ofReal_eq_zero,weight_zero] at w
  exact sub_eq_zero.mp w

end ClockNetwork.SignWindow
end

-- ClockSignWindowForever.lean

/-!
One basis matching every time defeats every experiment on finitely many labelled dates, including repeated dates, arbitrarily late and nonconsecutive selections.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

theorem all_vectors (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (h : Strip d f g c) :
    ∃ U, BasisChange U ∧ ∀ i, U *ᵥ f i = c i • g i := by
  obtain ⟨U,e,m⟩ := begin_frame h
  refine ⟨U,e,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n d with l|l
    · exact m n l
    exact advance u v b h e l ih

theorem forever (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (h : Strip d f g c) : RayFrame.Same f g := by
  obtain ⟨U,e,m⟩ := all_vectors u v b h
  refine ⟨U,e,fun i => ?_⟩
  rw [send,m,Quadrature.scaled,h.1 i,one_smul]

theorem choice {I : Type} (h : RayFrame.Same f g) (k : I → ℕ) :
    RayFrame.Same (f ∘ k) (g ∘ k) := by
  obtain ⟨U,e,m⟩ := h
  exact ⟨U,e,fun i => m (k i)⟩

theorem never {I : Type} [Fintype I] (h : RayFrame.Same f g) (k : I → ℕ)
    (M : Operator (I → X)) :
    ∃ U, BasisChange U ∧ RayFrame.chance M (f ∘ k) (g ∘ k) U ≤ 1/2 :=
  blocked (choice h k) M

theorem first (u : Orbit f) (b : Fintype.card X ≤ d) :
    ∃ t, 0 < t ∧ t ≤ d ∧ lag f t ≠ 0 ∧ ∀ i, 0 < i → i < t → lag f i = 0 := by
  have a : ∃ t, 0 < t ∧ t ≤ d ∧ lag f t ≠ 0 := by
    by_contra! h
    have q : dot (f d) (f d) = 0 := by
      apply past u b le_rfl
      intro i p _
      have e := stationary u i (d-i)
      rw [Nat.add_sub_of_le p.le,h _ (by omega) (by omega)] at e
      rw [← dual,e,map_zero]
    simp [u.normal d] at q
  obtain ⟨x,y,z⟩ := Nat.find_spec a
  refine ⟨_,x,y,z,?_⟩
  intro j p e
  by_contra n
  exact Nat.find_min a e ⟨p,by omega,n⟩

end ClockNetwork.SignWindow
end

-- ClockSignWindowPhase.lean

/-!
Failure to discriminate a finite prefix fixes relative phases on every overlap edge. A single nonzero lag enforces one common phase multiplier throughout that prefix.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

def Initial (n : ℕ) (f g : ℕ → X → ℂ) (c : ℕ → ℂ) :=
  (∀ i, Complex.normSq (c i) = 1) ∧ ∀ i < n, ∀ j < n, Agrees f g c i j

theorem phase_match (u : Orbit f) (v : Orbit g) :
    ¬Window f g n ↔ ∃ c, Initial n f g c := by
  rw [Window,criterion (cut u n) (cut v n),not_not,equality (cut u n) (cut v n)]
  constructor
  · rintro ⟨k,w,r⟩
    let c (i : ℕ) := if p : i < n then k ⟨i,p⟩ else 1
    refine ⟨c,?_,?_⟩
    · intro i
      by_cases a : i < n <;> simp [c,a,w]
    intro i a j b
    simpa only [Agrees,c,dif_pos a,dif_pos b,sectionOf] using r ⟨i,a⟩ ⟨j,b⟩
  rintro ⟨c,w,h⟩
  exact ⟨fun i => c i.val,fun i => w i.val,fun i j => h _ i.isLt _ j.isLt⟩

theorem lag_eq (u : Orbit f) (v : Orbit g) :
    Agrees f g c i (i+t) ↔ lag f t = conj (c i) * c (i+t) * lag g t := by
  rw [Agrees,stationary u,stationary v]

theorem multiplier (u : Orbit f) (v : Orbit g) (h : Initial n f g c)
    (r : lag f t ≠ 0) (k : t < n) :
    ∃ a : ℂ, Complex.normSq a = 1 ∧ ∀ i, i+t < n → c (i+t) = a*c i := by
  have e (i : ℕ) (l : i+t < n) := (lag_eq u v).mp (h.2 i (by omega) _ l)
  have z : lag f t = conj (c 0) * c t * lag g t := by
    simpa only [zero_add] using e 0 (by omega)
  have y : lag g t ≠ 0 := by
    intro a
    exact r (by rw [z,a,mul_zero])
  refine ⟨conj (c 0) * c t,?_,?_⟩
  · rw [Complex.normSq_mul,Complex.normSq_conj,h.1,h.1,mul_one]
  intro i l
  have a := mul_right_cancel₀ y ((e i l).symm.trans z)
  rw [← a,mul_right_comm,← Complex.normSq_eq_conj_mul_self,h.1,Complex.ofReal_one,one_mul]

end ClockNetwork.SignWindow
end

-- ClockSignWindowContinue.lean

/-!
Continue the list phases to all nonnegative dates. A shift by the first nonzero lag multiplies the phase by a constant, so every local phase test repeats.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

def repeatPhase (t : ℕ) (a : ℂ) (c : ℕ → ℂ) (i : ℕ) :=
  a^(i/t) * c (i%t)

theorem repeats (h : 0 < t) (i : ℕ) :
    repeatPhase t a c (i+t) = a * repeatPhase t a c i := by
  rw [repeatPhase,repeatPhase,Nat.add_div_right _ h,Nat.add_mod_right,pow_succ',
    mul_assoc]

theorem unit_repeat (e : Complex.normSq a = 1) (w : ∀ i, Complex.normSq (c i) = 1)
    (i : ℕ) : Complex.normSq (repeatPhase t a c i) = 1 := by
  rw [repeatPhase,Complex.normSq_mul,map_pow,e,w,one_pow,mul_one]

theorem on_prefix (h : 0 < t) (q : ∀ i, i+t < n → c (i+t) = a*c i) :
    ∀ i < n, repeatPhase t a c i = c i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro k
    rcases lt_or_ge i t with l|l
    · rw [repeatPhase,Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l,pow_zero,one_mul]
    conv_lhs => rw [← Nat.sub_add_cancel l]
    rw [repeats h,ih _ (by omega) (by omega),← q _ (by omega),Nat.sub_add_cancel l]

def Ratios (c : ℕ → ℂ) (i j : ℕ) := conj (c i) * c (i+j)

theorem period (w : ∀ i, c (i+t) = a*c i) (e : Complex.normSq a = 1)
    (i j : ℕ) : Ratios c (i+t) j = Ratios c i j := by
  rw [Ratios,add_right_comm,w,w,map_mul,mul_mul_mul_comm,
    ← Complex.normSq_eq_conj_mul_self,e,Complex.ofReal_one,one_mul,Ratios]

theorem reduce (h : 0 < t) (w : ∀ i, c (i+t) = a*c i)
    (e : Complex.normSq a = 1) (i j : ℕ) :
    Ratios c i j = Ratios c (i%t) j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge i t with l|l
    · rw [Nat.mod_eq_of_lt l]
    conv_lhs => rw [← Nat.sub_add_cancel l]
    rw [period w e,ih _ (by omega)]
    have m := Nat.add_mod_right (i-t) t
    rw [Nat.sub_add_cancel l] at m
    rw [← m]

end ClockNetwork.SignWindow
end

-- ClockSignWindowStrip.lean

/-!
A window covers every relevant local test once it contains each active lag starting in every residue class modulo the pivot. The pivot itself needs only one occurrence.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

theorem silent (u : Orbit f) (v : Orbit g) (h : Initial n f g c) (k : l < n)
    (b : lag f l = 0) : lag g l = 0 := by
  have e := (lag_eq u v).mp (h.2 0 (by omega) (0+l) (by omega))
  have r (i : ℕ) : c i ≠ 0 := fun q => by simpa [q] using h.1 i
  have p : conj (c 0) ≠ 0 := by simpa using r 0
  rw [b] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero p (r _))

theorem pivot (u : Orbit f) (v : Orbit g) (w : ∀ i, Complex.normSq (r i) = 1)
    (q : ∀ i, r (i+t) = a*r i) (p : Agrees f g r 0 (0+t)) (i : ℕ) :
    Agrees f g r i (i+t) := by
  have e (j : ℕ) : conj (r j) * r (j+t) = a := by
    rw [q,mul_left_comm,← Complex.normSq_eq_conj_mul_self,w,Complex.ofReal_one,mul_one]
  rw [lag_eq u v,e]
  rwa [lag_eq u v,e] at p

theorem complete (u : Orbit f) (v : Orbit g) (h : Initial n f g c)
    (p : 0 < t) (k : t ≤ d) (b : d < n) (q : lag f t ≠ 0)
    (e : ∀ l ≤ d, l ≠ t → lag f l ≠ 0 → t+l ≤ n) :
    ∃ r, Strip d f g r := by
  obtain ⟨a,m,r⟩ := multiplier u v h q (by omega)
  let z := repeatPhase t a c
  have w : ∀ i, Complex.normSq (z i) = 1 := unit_repeat m h.1
  have l : ∀ i, z (i+t) = a*z i := repeats p
  have a0 (i j : ℕ) (a1 : i < n) (y : j < n) : Agrees f g z i j := by
    unfold Agrees
    rw [show z i = c i from on_prefix p r i a1,show z j = c j from on_prefix p r j y]
    exact h.2 i a1 j y
  refine ⟨z,w,?_⟩
  intro i j x y
  obtain ⟨l',rfl⟩ := Nat.exists_eq_add_of_le x
  by_cases same : l' = t
  · subst l'
    exact pivot u v w l (a0 _ _ (by omega) (by omega)) _
  rw [lag_eq u v]
  by_cases nz : lag f l' = 0
  · rw [silent u v h (by omega) nz,nz,mul_zero]
  have box := e l' (by omega) same nz
  have b0 := Nat.mod_lt i p
  change lag f l' = Ratios z i l' * lag g l'
  rw [reduce p l m]
  exact (lag_eq u v).mp (a0 _ _ (by omega) (by omega))

end ClockNetwork.SignWindow
end

-- ClockSignWindowBound.lean

/-!
A finite complete decision window for any two time-homogeneous pure records. Exact common basis agreement in it propagates to all times.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

theorem no_later (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 0 < t) (k : t ≤ d) (a : d < n) (q : lag f t ≠ 0)
    (e : ∀ l ≤ d, l ≠ t → lag f l ≠ 0 → t+l ≤ n)
    (h : ¬ Window f g n) : RayFrame.Same f g := by
  obtain ⟨c,z⟩ := (phase_match u v).mp h
  obtain ⟨_,w⟩ := complete u v z p k a q e
  exact forever u v b w

theorem adverse (h : RayFrame.Same f g) (n : ℕ) : ¬ Window f g n :=
  excludes (choice h (fun j : Fin n => j.val))

theorem active (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 0 < t) (k : t ≤ d) (q : lag f t ≠ 0) :
    Window f g (d+t) ↔ ¬RayFrame.Same f g := by
  constructor
  · exact fun a h => adverse h _ a
  intro a
  by_contra y
  exact a (no_later u v b p k (by omega) q (by intros;omega) y)

theorem adjacent (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 0 < d) (q : lag f 1 ≠ 0) :
    Window f g (d+1) ↔ ¬RayFrame.Same f g :=
  active u v b one_pos p q

theorem universal (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 2 ≤ d) : Window f g (2*d-1) ↔ ¬RayFrame.Same f g := by
  constructor
  · exact fun a h => adverse h _ a
  intro a
  by_contra h
  obtain ⟨t,r,k,q,_⟩ := first u b
  exact a (no_later u v b r k (by omega) q (by intros;omega) h)

theorem arbitrary (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 2 ≤ d) (h : ¬ Window f g (2*d-1)) {I : Type} [Fintype I]
    (k : I → ℕ) (M : Operator (I → X)) :
    ∃ U, BasisChange U ∧ RayFrame.chance M (f ∘ k) (g ∘ k) U ≤ 1/2 := by
  rw [universal u v b p,not_not] at h
  exact never h k M

theorem iff_window (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 2 ≤ d) :
    Window f g (2*d-1) ↔ ∃ n, Window f g n := by
  refine ⟨fun t => ⟨_,t⟩,?_⟩
  rintro ⟨n,w⟩
  exact (universal u v b p).mpr fun z => adverse z n w

end ClockNetwork.SignWindow
end

-- ClockSignWindowUnitary.lean

/-!
Specialize the record theorem to genuine discrete pure-state clocks. Reversing the sign of the unitary step conjugates the Gram matrix, without imposing a real basis on the source.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

def run (U : Mat X) (x : X → ℂ) (n : ℕ) := (U^n) *ᵥ x

def Direction (U : Mat X) (x : X → ℂ) (n : ℕ) :=
  Window (run U x) (run U.conjTranspose x) n

theorem zero (U : Mat X) (x : X → ℂ) : run U x 0 = x := by
  rw [run,pow_zero,Matrix.one_mulVec]

theorem next (U : Mat X) (x : X → ℂ) (n : ℕ) :
    run U x (n+1) = U *ᵥ run U x n := by
  rw [run,run,pow_succ',Matrix.mulVec_mulVec]

theorem clock (h : BasisChange U) (e : dot x x = 1) : Orbit (run U x) :=
  unitary (next U x) h (by rw [zero,e])

theorem opposite (h : BasisChange U) (e : dot x x = 1) :
    Orbit (run U.conjTranspose x) := clock (CycleMaximum.dual h) e

theorem backwards (U : Mat X) (x : X → ℂ) (l : ℕ) :
    lag (run U.conjTranspose x) l = conj (lag (run U x) l) := by
  rw [lag,lag,zero,zero,run,run,← Matrix.conjTranspose_pow,RayFrame.adjoint]

theorem mirror (h : BasisChange U) (e : dot x x = 1) :
    Mirror (run U x) (run U.conjTranspose x) := by
  have o (i j : ℕ) (k : i ≤ j) :
      dot (run U.conjTranspose x i) (run U.conjTranspose x j) =
        conj (dot (run U x i) (run U x j)) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le k
    rw [stationary (opposite h e),stationary (clock h e),backwards]
  intro i j
  rcases le_total i j with q|q
  · exact o i j q
  rw [← dual,o j i q,dual]

theorem test (h : BasisChange U) (e : dot x x = 1) (n : ℕ) :
    Direction U x n ↔ ∃ p, (loopValue p (sectionOf (run U x) n)).im ≠ 0 :=
  RayFrame.sign (cut (clock h e) n) (cut (opposite h e) n)
    (fun i j => mirror h e i.val j.val)

theorem identify (h : BasisChange U) (e : dot x x = 1) (b : Fintype.card X ≤ d)
    (a : 2 ≤ d) : Direction U x (2*d-1) ↔ ∃ n, Direction U x n :=
  iff_window (clock h e) (opposite h e) b a

end ClockNetwork.SignWindow
end
