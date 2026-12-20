import Direction.Realization

-- ClockLateSignGate.lean

/-!
Build a unitary scattering step on two selected modes. Orthogonality of the columns verifies the whole operator, including all spectators.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}

def ket (i : X) (j : X) : ℂ := if j=i then 1 else 0

theorem value (i : X) (x : X → ℂ) : dot (ket i) x = x i := by
  simp [dot,ket]

theorem basis (i j : X) : dot (ket i) (ket j) = if i=j then 1 else 0 :=
  value ..

def mode (u v : X) (a b : ℝ) (z : ℂ) (i : X) :=
  if i=u then (a:ℂ) • ket u + (b:ℂ) • ket v
  else if i=v then z • ((b:ℂ) • ket u - (a:ℂ) • ket v)
  else ket i

def gate (u v : X) (a b : ℝ) (z : ℂ) : Mat X := fun i j => mode u v a b z j i

theorem column (u v : X) (a b : ℝ) (z : ℂ) (i : X) :
    (gate u v a b z) *ᵥ ket i = mode u v a b z i := by
  funext j
  simp [Matrix.mulVec,dotProduct,ket,gate]

theorem dot_plus (x y z : X → ℂ) :
    dot (x+y) z = dot x z + dot y z := by
  rw [← dual,dot_add_r,map_add,dual,dual]

theorem orthogonal {u v : X} (d : u ≠ v) (h : a^2+b^2=1)
    (k : Complex.normSq z = 1) (i j : X) :
    dot (mode u v a b z i) (mode u v a b z j) = if i=j then 1 else 0 := by
  have e : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
  have w : conj z*z=1 := by rw [← Complex.normSq_eq_conj_mul_self,k,Complex.ofReal_one]
  unfold mode
  split_ifs <;> subst_vars <;>
    simp only [dot_plus,dot_add_r,dot_sub_l,dot_sub_r,dot_scale_l,dot_scale_r,
      basis,Complex.conj_ofReal] <;> simp_all [@eq_comm X]
  all_goals first | ring1 | right; ring1 | linear_combination e | linear_combination w + conj z * z * e

theorem unitary_gate {u v : X} (d : u ≠ v) (h : a^2+b^2=1) (k : Complex.normSq z = 1) :
    BasisChange (gate u v a b z) := by
  ext i j
  rw [Matrix.one_apply]
  exact orthogonal d h k i j

end ClockNetwork.LateSign
end

-- ClockLateSignClock.lean

/-!
Use a cycle of length n+1 and one extra mode. Only the return from the last position and the extra mode feed the two-mode gate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}

abbrev Space (n : ℕ) := Option (Fin (n+1))

def head (n : ℕ) : Space n := some 0
def start (n : ℕ) := ket (head n)
def extra (n : ℕ) := ket (X:=Space n) none

def cycle (n : ℕ) : Equiv.Perm (Space n) := Equiv.optionCongr (finRotate (n+1))

def step (n : ℕ) (a b : ℝ) (z : ℂ) :=
  gate (head n) none a b z * UnitaryAverage.relabel (cycle n).symm

def orbit (n : ℕ) (a b : ℝ) (z : ℂ) := run (step n a b z) (start n)

theorem size (n : ℕ) : Fintype.card (Space n) = n+2 := by
  simp [Space]

theorem valid (n : ℕ) (h : a^2+b^2=1) (k : Complex.normSq z = 1) :
    BasisChange (step n a b z) :=
  UnitaryAverage.compose (unitary_gate (by simp [head]) h k)
    (UnitaryAverage.permutation (cycle n).symm.injective)

theorem ready (n : ℕ) : dot (start n) (start n) = 1 := by
  simp [start,basis]

theorem source (n : ℕ) (h : a^2+b^2=1) (k : Complex.normSq z = 1) :
    Orbit (orbit n a b z) := SignWindow.clock (valid n h k) (ready _)

theorem rotate (p : Equiv.Perm X) (i : X) :
    UnitaryAverage.relabel p.symm *ᵥ ket i = ket (p i) := by
  funext j
  simp [Matrix.mulVec,dotProduct,UnitaryAverage.relabel,ket,Equiv.symm_apply_eq]

theorem action (n : ℕ) (a b : ℝ) (z : ℂ) (i : Space n) :
    step n a b z *ᵥ ket i = mode (head n) none a b z (cycle n i) := by
  rw [step,← Matrix.mulVec_mulVec,rotate,column]

theorem shift (a b : ℝ) (z : ℂ) (h : i < n) :
    step n a b z *ᵥ ket (some ⟨i,by omega⟩) = ket (some ⟨i+1,by omega⟩) := by
  rw [action]
  have q : cycle n (some ⟨i,by omega⟩) = some ⟨i+1,by omega⟩ :=
    congrArg some (finRotate_of_lt h)
  have e : (⟨i+1,by omega⟩ : Fin (n+1)) ≠ 0 := by simp [Fin.ext_iff]
  simp [q,mode,head,e]

theorem exit_step (n : ℕ) (a b : ℝ) (z : ℂ) :
    step n a b z *ᵥ extra n = z • ((b:ℂ) • start n - (a:ℂ) • extra n) := by
  rw [extra,action,show cycle n none = none from rfl]
  simp [mode,head,start]

end ClockNetwork.LateSign
end

-- ClockLateSignReturn.lean

/-!
Calculate the first nonzero overlap and a vector recurrence for every subsequent return to the source.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}

theorem early (a b : ℝ) (z : ℂ) (h : i ≤ n) :
    orbit n a b z i = ket (some ⟨i,by omega⟩) := by
  induction i with
  | zero => exact SignWindow.zero _ _
  | succ i ih =>
    unfold orbit
    rw [SignWindow.next,← orbit,ih (by omega),shift _ _ _ (by omega)]

theorem wrap (n : ℕ) (a b : ℝ) (z : ℂ) :
    orbit n a b z (n+1) = (a:ℂ) • start n + (b:ℂ) • extra n := by
  unfold orbit
  rw [SignWindow.next,← orbit,early _ _ _ le_rfl,action]
  have q : cycle n (some ⟨n,by omega⟩) = head n := congrArg some finRotate_last
  rw [q,mode,if_pos rfl]
  rfl

theorem returns (n : ℕ) (a b : ℝ) (z : ℂ) :
    lag (orbit n a b z) (n+1) = (a:ℂ) := by
  rw [SignWindow.lag,wrap,orbit,SignWindow.zero,dot_add_r,dot_scale_r,dot_scale_r,ready]
  simp [start,extra,basis,head]

theorem quiet (a b : ℝ) (z : ℂ) (p : 0 < i) (h : i ≤ n) :
    lag (orbit n a b z) i = 0 := by
  rw [SignWindow.lag,early _ _ _ h,orbit,SignWindow.zero,start,basis]
  simp [head,Fin.ext_iff,p.ne]

omit [Fintype X] in
theorem combine (h : a^2+b^2=1) (u v : X → ℂ) (z : ℂ) :
    (b:ℂ) • z • ((b:ℂ) • u - (a:ℂ) • v) =
      z • (u - (a:ℂ) • ((a:ℂ) • u + (b:ℂ) • v)) := by
  have e : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
  calc
    _ = z • ((((a:ℂ)^2+(b:ℂ)^2) • u) -
        (a:ℂ) • ((a:ℂ) • u + (b:ℂ) • v)) := by module
    _ = _ := by rw [e,one_smul]

theorem relation (n : ℕ) (h : a^2+b^2=1) (z : ℂ) :
    orbit n a b z (n+1+1) = (a:ℂ) • orbit n a b z 1 +
      z • (orbit n a b z 0 - (a:ℂ) • orbit n a b z (n+1)) := by
  unfold orbit
  rw [SignWindow.next _ _ (n+1),SignWindow.next _ _ 0,SignWindow.zero,← orbit,wrap,
    Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,exit_step,combine h]

end ClockNetwork.LateSign
end

-- ClockLateSignEcho.lean

/-!
The return amplitudes on the first two traversals. At the last date two contributions meet. The second one carries the phase accumulated in the extra mode.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)

def power (U : Mat X) (i : ℕ) := U^i

theorem travel (U : Mat X) (x : X → ℂ) (i j : ℕ) :
    power U i *ᵥ SignWindow.run U x j = SignWindow.run U x (i+j) := by
  rw [power,SignWindow.run,SignWindow.run,Matrix.mulVec_mulVec,pow_add]

def echo (n : ℕ) (a b : ℝ) (z : ℂ) := SignWindow.lag (orbit n a b z)

theorem recurrence (n i : ℕ) (h : a^2+b^2=1) (z : ℂ) :
    let f := echo n a b z
    f (n+1+(i+1)) = (a:ℂ)*f (i+1) + z*(f i - (a:ℂ)*f (n+1+i)) := by
  have q := congrArg (fun y => power (step n a b z) i *ᵥ y) (relation n h z)
  simp only [orbit,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub] at q
  simp only [travel,add_zero] at q
  rw [show i+(n+1+1)=n+1+(i+1) by omega,show i+(n+1)=n+1+i by omega] at q
  dsimp only [echo,SignWindow.lag,orbit]
  rw [q,dot_add_r,dot_scale_r,dot_scale_r,dot_sub_r,dot_scale_r]

theorem empty (p : 0 < i) (e : i ≤ n) : echo n a b z i = 0 :=
  quiet _ _ _ p e

theorem initial (n : ℕ) (a b : ℝ) (z : ℂ) : echo n a b z 0 = 1 := by
  rw [echo,SignWindow.lag,orbit,SignWindow.zero,ready]

theorem return_value (n : ℕ) (a b : ℝ) (z : ℂ) : echo n a b z (n+1) = (a:ℂ) :=
  returns ..

theorem second (h : a^2+b^2=1) (z : ℂ) (p : i ≤ n) :
    echo n a b z (n+1+(i+1)) = (a:ℂ)*echo n a b z (i+1) +
      (b:ℂ)^2 * (-(a:ℂ))^i * z^(i+1) := by
  induction i with
  | zero =>
    have k : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
    have e := recurrence n 0 h z
    dsimp only at e
    rw [e,initial,add_zero,return_value]
    linear_combination -z*k
  | succ i ih =>
    have e := recurrence n (i+1) h z
    dsimp only at e
    rw [e,ih (by omega),empty (by omega : 0 < i+1) (by omega),
      pow_succ (-(a:ℂ)),pow_succ z (i+1)]
    ring

theorem final_echo (n : ℕ) (h : a^2+b^2=1) (z : ℂ) :
    echo n a b z (2*(n+1)) = (a:ℂ)^2 + (b:ℂ)^2 * (-(a:ℂ))^n * z^(n+1) := by
  rw [two_mul,second h z le_rfl,return_value,pow_two (a:ℂ)]

end ClockNetwork.LateSign
end

-- ClockLateSignMask.lean

/-!
For the first two traversals only edges between the two halves can carry phase. Reuse the same power of the phase on corresponding positions, proving exact frame indistinguishability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)

def correction (t : ℕ) (z : ℂ) (j : ℕ) := (z^2)^(j%t)

theorem correct_lag (h : a^2+b^2=1) (k : Complex.normSq z = 1)
    (q : i ≤ n) :
    echo n a b z (n+1+i) = (z^2)^i * conj (echo n a b z (n+1+i)) := by
  cases i with
  | zero => simp [return_value]
  | succ i =>
    have w : (z^2)^(i+1) * conj (z^(i+1)) = z^(i+1) := by
      rw [map_pow,← mul_pow,show z^2 * conj z = z by
        rw [pow_two,mul_assoc,Complex.mul_conj,k,Complex.ofReal_one,mul_one]]
    rw [second h z (by omega),empty (by omega : 0 < i+1) q,mul_zero,zero_add,
      map_mul,map_mul,map_pow,map_pow,map_neg,Complex.conj_ofReal,Complex.conj_ofReal]
    rw [mul_left_comm,w]

theorem reuse (h : Complex.normSq z = 1) (a : i+t+j < 2*t) :
    conj (correction t z i) * correction t z (i+(t+j)) = (z^2)^j := by
  have b : i < t := by omega
  have e : i+j < t := by omega
  have c : Complex.normSq ((z^2)^i) = 1 := by rw [map_pow,map_pow,h,one_pow,one_pow]
  rw [correction,correction,Nat.mod_eq_of_lt b,show i+(t+j) = i+j+t by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt e,pow_add,← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self,c,Complex.ofReal_one,one_mul]

theorem fit_forward (h : a^2+b^2=1) (k : Complex.normSq z = 1)
    (p : i+j < 2*(n+1)) :
    let f := orbit n a b z
    let g := SignWindow.run (step n a b z).conjTranspose (start n)
    Agrees f g (correction (n+1) z) i (i+j) := by
  dsimp only
  rw [lag_eq (source n h k) (opposite (valid n h k) (ready n)),backwards]
  change echo n a b z j = _ * conj (echo n a b z j)
  rcases eq_or_ne j 0 with rfl|w
  · have e : Complex.normSq (correction (n+1) z i) = 1 := by
      rw [correction,map_pow,map_pow,k,one_pow,one_pow]
    rw [initial,add_zero,← Complex.normSq_eq_conj_mul_self,e,map_one,
      Complex.ofReal_one,one_mul]
  rcases lt_or_ge j (n+1) with m|m
  · rw [empty (by omega : 0 < j) (by omega),map_zero,mul_zero]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le m
  rw [reuse k (by omega)]
  exact correct_lag h k (by omega)

end ClockNetwork.LateSign
end

-- ClockLateSignSilent.lean

/-!
A single unitary matches the two chronological lists before the last return. Any experiment using only these dates, even with repeats or unrestricted effects, has some adverse frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)

theorem phases (h : a^2+b^2=1) (k : Complex.normSq z = 1) (p : m ≤ 2*(n+1)) :
    Initial m (orbit n a b z) (SignWindow.run (step n a b z).conjTranspose (start n))
      (correction (n+1) z) := by
  refine ⟨fun i => ?_,?_⟩
  · rw [correction,map_pow,map_pow,k,one_pow,one_pow]
  intro i q j e
  rcases le_total i j with r|r
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le r
    exact fit_forward h k (by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le r
  exact other (fit_forward h k (by omega))

theorem too_early (h : a^2+b^2=1) (k : Complex.normSq z = 1) (p : m ≤ 2*(n+1)) :
    ¬Direction (step n a b z) (start n) m :=
  (phase_match (source n h k) (opposite (valid n h k) (ready n))).mpr ⟨_,phases h k p⟩

theorem selected (h : a^2+b^2=1) (k : Complex.normSq z = 1) {I : Type} [Fintype I]
    (j : I → ℕ) (p : ∀ i, j i < 2*(n+1)) (M : Operator (I → Space n)) :
    ∃ U, BasisChange U ∧ RayFrame.chance M ((orbit n a b z) ∘ j)
      ((SignWindow.run (step n a b z).conjTranspose (start n)) ∘ j) U ≤ 1/2 := by
  have q := phases h k (le_refl (2*(n+1)))
  refine stopped (c:=correction (n+1) z ∘ j) ?_ M
  exact ⟨fun i => q.1 _,fun i l => q.2 _ (p i) _ (p l)⟩

end ClockNetwork.LateSign
end

-- ClockLateSignTriangle.lean

/-!
A nonreal triangle within the observation window precludes every matching choice of local phases. Its two legs may have different lengths.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

def triangle (f : ℕ → X → ℂ) (i j : ℕ) :=
  lag f i * lag f j * conj (lag f (i+j))

theorem edges (u : Orbit f) (i j : ℕ) :
    triangle f i j = dot (f 0) (f i) * dot (f i) (f (i+j)) * dot (f (i+j)) (f 0) := by
  rw [triangle,stationary u]
  unfold SignWindow.lag
  rw [dual]

theorem invariant (u : Orbit f) (v : Orbit g) (k : Initial m f g c)
    (q : i+j < m) : triangle f i j = triangle g i j := by
  have p (l : ℕ) : conj (c l) * c l = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,k.1,Complex.ofReal_one]
  rw [edges u,edges v,show dot (f 0) (f i) = _ from k.2 0 (by omega) i (by omega),
    show dot (f i) (f (i+j)) = _ from k.2 i (by omega) _ q,
    show dot (f (i+j)) (f 0) = _ from k.2 _ q 0 (by omega)]
  linear_combination
    (dot (g 0) (g i) * dot (g i) (g (i+j)) * dot (g (i+j)) (g 0)) *
      (conj (c i) * c i * conj (c (i+j)) * c (i+j) * p 0 +
       conj (c (i+j)) * c (i+j) * p i + p (i+j))

theorem reversed (e : Mirror f g) (i j : ℕ) : triangle g i j = conj (triangle f i j) := by
  simp only [triangle,SignWindow.lag,e _,map_mul]

theorem reveal (u : Orbit f) (v : Orbit g) (e : Mirror f g) (q : i+j < m)
    (h : (triangle f i j).im ≠ 0) : Window f g m := by
  by_contra s
  obtain ⟨c,k⟩ := (phase_match u v).mp s
  have r := congrArg Complex.im ((invariant u v k q).trans (reversed e i j))
  rw [Complex.conj_im] at r
  exact h (by linarith)

end ClockNetwork.LateSign
end

-- ClockLateSignOdds.lean

/-!
Exact minimax score for three selected ports under an unknown common basis. Reversal conjugates the three-cycle and preserves all two-cycle traces.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

def sample (f : ℕ → X → ℂ) (i j : ℕ) :=
  CycleProbe.copies (ray (f 0)) (ray (f i)) (ray (f (i+j)))

theorem prepared (u : Orbit f) (i : ℕ) : State (ray (f i)) := by
  refine ⟨ray_psd _,?_⟩
  rw [trace_ray,← dot_self,u.normal]

theorem swap_trace (x y : X → ℂ) : (ray x * ray y).trace = dot x y * dot y x := by
  rw [ray,ray,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,
    dotProduct_smul,dotProduct_comm x,smul_eq_mul]
  rfl

theorem same_pairs (e : Mirror f g) (i j : ℕ) :
    (ray (f i)*ray (f j)).trace = (ray (g i)*ray (g j)).trace := by
  rw [swap_trace,swap_trace,e i j,e j i,dual,dual,mul_comm]

theorem phase_eq (u : Orbit f) (i j : ℕ) :
    CycleProbe.phase (ray (f 0)) (ray (f i)) (ray (f (i+j))) = triangle f i j := by
  rw [CycleProbe.phase,SpreadPair.trace_vectors,edges u]
  rfl

theorem odds (u : Orbit f) (v : Orbit g) (e : Mirror f g) (i j : ℕ) :
    CycleMaximum.Exact (sample f i j) (sample g i j)
      (1/2 + |(triangle f i j).im|/Real.sqrt 3) := by
  have p := FrameOrder.products (prepared u 0) (prepared u i) (prepared u (i+j))
    (prepared v 0) (prepared v i) (prepared v (i+j))
    (same_pairs e 0 i) (same_pairs e i (i+j)) (same_pairs e 0 (i+j))
  rw [phase_eq u,phase_eq v,reversed e,FrameOrder.imaginary_axis] at p
  exact p

end ClockNetwork.LateSign
end

-- ClockLateSignSignal.lean

/-!
Evaluate the first useful phase around the three dates 0, n+1, 2(n+1). A fixed root of i puts it in quadrature.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

def turn (n : ℕ) := ToneRead.spin (Real.pi/2 / (n+1:ℕ))

theorem turn_unit (n : ℕ) : Complex.normSq (turn n) = 1 := by
  rw [turn,Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow]

theorem quadrature (n : ℕ) : turn n ^ (n+1) = Complex.I := by
  have q : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  rw [turn,ToneRead.power,mul_div_cancel₀ _ q]
  apply Complex.ext
  · rw [(ToneRead.components _).1,Real.cos_pi_div_two,Complex.I_re]
  · rw [(ToneRead.components _).2,Real.sin_pi_div_two,Complex.I_im]

theorem signal (n : ℕ) (h : a^2+b^2=1) (z : ℂ) :
    |(triangle (orbit n a b z) (n+1) (n+1)).im| =
      b^2 * |a|^(n+2) * |(z^(n+1)).im| := by
  change |(echo n a b z (n+1) * echo n a b z (n+1) * conj (echo n a b z _)).im| = _
  rw [← two_mul,final_echo n h,return_value,← pow_two,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,
    Complex.ofReal_re,Complex.conj_im,Complex.add_im,Complex.ofReal_im,zero_add,
    Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re]
  simp only [abs_mul,abs_neg,abs_pow,pow_add,sq_abs]
  ring

theorem strength (n : ℕ) (h : a^2+b^2=1) (p : 0 < a) :
    |(triangle (orbit n a b (turn n)) (n+1) (n+1)).im| = b^2 * a^(n+2) := by
  rw [signal n h,quadrature,Complex.I_im,abs_one,mul_one,abs_of_pos p]

end ClockNetwork.LateSign
end

-- ClockLateSignThreshold.lean

/-!
Both sides of the cutoff for every dimension d ≥ 2. At the cutoff, only three of the observed rays are needed for a strict advantage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

theorem threshold (n m : ℕ) (h : a^2+b^2=1) (p : 0 < a) (q : 0 < b) :
    Direction (step n a b (turn n)) (start n) m ↔ 2*(n+2)-1 ≤ m := by
  have k := turn_unit n
  refine ⟨fun e => by
    by_contra t
    exact too_early h k (by omega) e,fun e => ?_⟩
  apply reveal (source n h k) (opposite (valid n h k) (ready n))
    (SignWindow.mirror (valid n h k) (ready n)) (i:=n+1) (j:=n+1) (by omega)
  apply abs_pos.mp
  rw [strength n h p]
  positivity

theorem three (n : ℕ) (h : a^2+b^2=1) (p : 0 < a) :
    CycleMaximum.Exact (sample (orbit n a b (turn n)) (n+1) (n+1))
      (sample (SignWindow.run (step n a b (turn n)).conjTranspose (start n)) (n+1) (n+1))
      (1/2 + b^2 * a^(n+2) / Real.sqrt 3) := by
  have k := turn_unit n
  rw [← strength n h p]
  exact odds (source n h k) (opposite (valid n h k) (ready n))
    (SignWindow.mirror (valid n h k) (ready n)) _ _

theorem sharp (d : ℕ) (b : 2 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      ∀ m, Direction U x m ↔ 2*d-1 ≤ m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [add_comm 2]
  have h : (3/5:ℝ)^2+(4/5:ℝ)^2=1 := by norm_num
  exact ⟨Space n,inferInstance,_,_,size n,valid n h (turn_unit n),ready n,
    fun m => threshold n m h (by norm_num) (by norm_num)⟩

end ClockNetwork.LateSign
end

-- ClockLateSignTune.lean

/-!
Optimize the signal in the three chosen ports over the splitter parameters. The proof uses Bernoulli's inequality and a factorization of the tangent error.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

def stay (d : ℕ) := Real.sqrt ((d:ℝ)/(d+2))
def leak (d : ℕ) := Real.sqrt (2/((d:ℝ)+2))
def peak (d : ℕ) := leak d ^ 2 * stay d ^ d

theorem tuning {d : ℕ} (p : 0 < d) : 0 < stay d ∧ 0 < leak d ∧
    stay d ^ 2 + leak d ^ 2 = 1 ∧ (d:ℝ) * leak d ^ 2 = 2 * stay d ^ 2 := by
  unfold stay leak
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [← add_div,div_self (by positivity)]
  · ring

theorem bound {d : ℕ} (p : 0 < d) (x : ℝ) (w : 0 ≤ x) :
    (1-x^2) * x^d ≤ peak d := by
  obtain ⟨u,v,h,k⟩ := tuning p
  unfold peak
  rcases w.eq_or_lt with rfl|a
  · rw [zero_pow p.ne',mul_zero]
    positivity
  have j : 1-x^2 ≤ leak d ^ 2 * (1 + d * (stay d / x - 1)) := by
    field_simp
    have e : 0 ≤ (x-stay d)^2 * (x+2*stay d) := by positivity
    linear_combination e - x * h + (x-stay d) * k
  calc
    _ ≤ leak d ^ 2 * (1 + d * (stay d / x - 1)) * x^d :=
      mul_le_mul_of_nonneg_right j (by positivity)
    _ ≤ leak d ^ 2 * (1 + (stay d / x - 1))^d * x^d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (one_add_mul_le_pow (by linarith [show 0 < stay d / x by positivity]) d)
        (sq_nonneg _)) (by positivity)
    _ = _ := by
      rw [add_sub_cancel, mul_assoc,← mul_pow,div_mul_cancel₀ _ a.ne']

end ClockNetwork.LateSign
end

-- ClockLateSignMaximum.lean

/-!
Exact first separating triangle in this family. The optimum here fixes three ports. No unrestricted many-port optimality assertion follows.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

theorem maximum (n : ℕ) (h : a^2+b^2=1) (k : Complex.normSq z=1) :
    |(triangle (orbit n a b z) (n+1) (n+1)).im| ≤ peak (n+2) := by
  have w : ‖z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at k
    nlinarith [norm_nonneg z]
  have e := Complex.abs_im_le_norm (z^(n+1))
  rw [norm_pow,w,one_pow] at e
  rw [signal n h]
  have p := bound (show 0 < n+2 by omega) |a| (abs_nonneg _)
  rw [sq_abs,show 1-a^2=b^2 by linarith] at p
  exact (mul_le_of_le_one_right (by positivity) e).trans p

theorem attain (n : ℕ) :
    let d := n+2
    let U := step n (stay d) (leak d) (turn n)
    let x := start n
    (∀ m, Direction U x m ↔ 2*d-1 ≤ m) ∧
    CycleMaximum.Exact (sample (SignWindow.run U x) (n+1) (n+1))
      (sample (SignWindow.run U.conjTranspose x) (n+1) (n+1))
      (1/2 + peak d / Real.sqrt 3) := by
  obtain ⟨p,q,h,_⟩ := tuning (show 0 < n+2 by omega)
  exact ⟨fun m => threshold n m h p q,three n h p⟩

theorem six : peak 6 = 27/256 := by
  have e : (6:ℕ) = 2*3 := rfl
  unfold peak stay leak
  push_cast
  rw [show (Real.sqrt ((6:ℝ)/(6+2)))^6 = ((6:ℝ)/(6+2))^3 by
    rw [show (6:ℕ) = 2*3 from e,pow_mul,Real.sq_sqrt (by norm_num)]]
  rw [Real.sq_sqrt (by positivity)]
  norm_num

end ClockNetwork.LateSign
end
