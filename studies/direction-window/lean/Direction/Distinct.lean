import Direction.Cycles

-- ClockFourDatesCycles.lean

/-!
Two graphs on four ports allow at most one nontrivial inverse pair. This finite check enumerates possible images of the labels, without a native evaluator.
-/
noncomputable section
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}

def turn : Equiv.Perm (Fin 4) where
  toFun := ![2,0,1,3]
  invFun := ![1,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def cross : Equiv.Perm (Fin 4) where
  toFun := ![2,3,1,0]
  invFun := ![3,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem cubic : turn*turn*turn=1 := by apply Equiv.ext; intro i; fin_cases i <;> rfl
theorem quartic : cross*cross*cross*cross=1 := by apply Equiv.ext; intro i; fin_cases i <;> rfl

theorem different : turn ≠ turn⁻¹ ∧ cross ≠ cross⁻¹ := by
  constructor <;> intro h
  · exact (by decide : (2:Fin 4) ≠ 1) (DFunLike.congr_fun h 0)
  · exact (by decide : (2:Fin 4) ≠ 3) (DFunLike.congr_fun h 0)

set_option synthInstance.maxSize 4096 in
theorem table : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (![a,b,c,d] a = 0 ∧ ![a,b,c,d] b = 1 ∧ ![a,b,c,d] c = 2 ∧ ![a,b,c,d] d = 3) ∨
    ((a ≠ 3 → b ≠ 3 → d ≠ 0 → d ≠ 1 →
      (a=2 ∧ b=0 ∧ c=1 ∧ d=3) ∨ (a=1 ∧ b=2 ∧ c=0 ∧ d=3)) ∧
     (a ≠ 1 → b ≠ 0 → c ≠ 3 → d ≠ 2 →
      (a=2 ∧ b=3 ∧ c=1 ∧ d=0) ∨ (a=3 ∧ b=2 ∧ c=0 ∧ d=1))) := by
  decide

theorem possibilities (p : Equiv.Perm (Fin 4)) :
    p*p=1 ∨
    ((p 0 ≠ 3 → p 1 ≠ 3 → p 3 ≠ 0 → p 3 ≠ 1 → p = turn ∨ p = turn⁻¹) ∧
     (p 0 ≠ 1 → p 1 ≠ 0 → p 2 ≠ 3 → p 3 ≠ 2 → p = cross ∨ p = cross⁻¹)) := by
  have a : ![p 0,p 1,p 2,p 3] = ⇑p := by funext i; fin_cases i <;> rfl
  have h := table (p 0) (p 1) (p 2) (p 3) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide))
  rw [a] at h
  rcases h with ⟨u,v,w,z⟩|⟨u,v⟩
  · left
    apply Equiv.ext; intro i
    fin_cases i
    exacts [u,v,w,z]
  right
  constructor
  · intro s t x y
    rcases u s t x y with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · left; apply Equiv.ext; intro i; fin_cases i; exacts [a,b,c,d]
    · right; apply Equiv.ext; intro i; fin_cases i; exacts [a,b,c,d]
  intro s t x y
  rcases v s t x y with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · left; apply Equiv.ext; intro i; fin_cases i; exacts [a,b,c,d]
  · right; apply Equiv.ext; intro i; fin_cases i; exacts [a,b,c,d]

end ClockNetwork.FourDates
end

-- ClockFourDatesGraph.lean

/-!
A fourth label orthogonal to two members of a triangle cannot contribute an imaginary product. Two disjoint orthogonal pairs allow only the alternating cycle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

theorem missing {i j : Fin 4} (e : (loopValue p F).im ≠ 0) (h : dot (F i) (F j) = 0) :
    p i ≠ j ∧ p j ≠ i := by
  constructor
  · intro b
    have x : loopValue p F = 0 :=
      prod_eq_zero (mem_univ i) (by rw [b,← dual (F i) (F j),h,map_zero])
    exact e (by rw [x,Complex.zero_im])
  intro b
  have x : loopValue p F = 0 := prod_eq_zero (mem_univ j) (by rw [b,h])
  exact e (by rw [x,Complex.zero_im])

theorem dangling (a : dot (F 0) (F 3) = 0) (b : dot (F 1) (F 3) = 0) :
    Isolated F turn := by
  refine ⟨different.1,fun p h k => ?_⟩
  rcases possibilities p with u|v
  · exact SparseCycle.real u F
  by_contra e
  rcases missing e a with ⟨c,d⟩
  rcases missing e b with ⟨r,s⟩
  exact (v.1 c r d s).elim h k

theorem alternating (a : dot (F 0) (F 1) = 0) (b : dot (F 2) (F 3) = 0) :
    Isolated F cross := by
  refine ⟨different.2,fun p h k => ?_⟩
  rcases possibilities p with u|v
  · exact SparseCycle.real u F
  by_contra e
  rcases missing e a with ⟨c,d⟩
  rcases missing e b with ⟨r,s⟩
  exact (v.2 c d r s).elim h k

theorem three (u : Normal F) : loopValue turn F =
    dot (F 0) (F 1) * dot (F 1) (F 2) * dot (F 2) (F 0) := by
  rw [loopValue,Fin.prod_univ_four]
  change dot (F 2) (F 0) * dot (F 0) (F 1) * dot (F 1) (F 2) * dot (F 3) (F 3) = _
  rw [u]
  ring

theorem four (F : Fin 4 → X → ℂ) : loopValue cross F =
    (dot (F 1) (F 2)*dot (F 0) (F 3)) *
      conj (dot (F 0) (F 2)*dot (F 1) (F 3)) := by
  rw [loopValue,Fin.prod_univ_four,map_mul,dual,dual]
  change dot (F 2) (F 0) * dot (F 3) (F 1) * dot (F 1) (F 2) * dot (F 0) (F 3) = _
  ring

end ClockNetwork.FourDates
end

-- ClockFourDatesReturns.lean

/-!
In the middle block of the orbit the residual propagates geometrically. Pairing it with the opposite edge removes the phase in the additional spacing.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

def factor (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => -b^2 * (a^2)^k

theorem bounded (h : a^2+b^2=1) (k : ℕ) : |factor a b k| ≤ 1 := by
  cases k with
  | zero => simp [factor]
  | succ k =>
    rw [factor,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg b),abs_of_nonneg (by positivity)]
    exact mul_le_one₀ (by nlinarith [sq_nonneg a]) (by positivity)
      (pow_le_one₀ (sq_nonneg _) (by nlinarith [sq_nonneg b]))

theorem step (h : a^2+b^2=1) (z : ℂ) (p : 0 < i) (e : i+k < n+1) :
    echo n a b z (n+1+(i+k)) =
      echo n a b z (i+(n+1)) * ((-(a:ℂ))^k * z^k) := by
  rw [FiveDates.internal h z (by omega) e,add_comm i (n+1),
    FiveDates.internal h z p (by omega),show i+k-1=i-1+k by omega,pow_add,pow_add]
  ring

theorem returnPair (h : a^2+b^2=1) (u : Complex.normSq z = 1) (e : k < n+1) :
    ((-(a:ℂ))^k * z^k) * conj (echo n a b z (n+1+k)) =
      (a:ℂ) * (factor a b k : ℂ) := by
  cases k with
  | zero =>
    simp [factor,LateSign.return_value]
  | succ k =>
    rw [FiveDates.internal h z (by omega) e,Nat.succ_sub_one,factor,map_mul,map_mul,map_pow,
      map_pow _ (-(a:ℂ)),map_neg,Complex.conj_ofReal,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_pow,
      Complex.ofReal_pow,pow_succ (-(a:ℂ))]
    have v : ((-(a:ℂ))^k)^2 = ((a:ℂ)^2)^k := by rw [← pow_mul,mul_comm,pow_mul,neg_sq]
    linear_combination (a:ℂ) * (b:ℂ)^2 * (-((-(a:ℂ))^k)^2 * LastWindow.cancel u (k+1) - v)

theorem adjacent (h : a^2+b^2=1) (z : ℂ) (p : 0 < i) (e : i < n+1) :
    echo n a b z (2*(n+1)-i) * echo n a b z (i+(n+1)) * (a:ℂ) =
      (b:ℂ)^2 * ((a:ℂ)^2 - echo n a b z (2*(n+1))) := by
  have y : (-(a:ℂ))^n = (-(a:ℂ))^(n-1) * (-(a:ℂ)) := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ n by omega)]
  rw [FiveDates.pair h z p e,LateSign.final_echo n h,y]
  ring

end ClockNetwork.FourDates
end

-- ClockFourDatesPhase.lean

/-!
The imaginary part of the alternating cycle is the central triangle multiplied by a real factor. Matching total lags cancels the common gauge.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

theorem balanced (c : Coordinates f n w a b z) (h : i+j=k+l) :
    SignWindow.lag f i * SignWindow.lag f j * conj (SignWindow.lag f k * SignWindow.lag f l) =
    echo n a b z i * echo n a b z j * conj (echo n a b z k * echo n a b z l) := by
  rw [← c.lags,← c.lags,← c.lags,← c.lags,mul_mul_mul_comm (w^i),
      mul_mul_mul_comm (w^k),← pow_add,← pow_add,h,map_mul _ (w^(k+l))]
  linear_combination -SignWindow.lag f i * SignWindow.lag f j * conj (SignWindow.lag f k * SignWindow.lag f l) * LastWindow.cancel c.phase (k+l)

theorem splitProduct (c : Coordinates f n w a b z) (p : 0 < i) (e : i+k < n+1) :
    SignWindow.lag f (2*(n+1)-i) * SignWindow.lag f (n+1+(i+k)) *
      conj (SignWindow.lag f (2*(n+1)) * SignWindow.lag f (n+1+k)) =
      ((b^2*factor a b k : ℝ) : ℂ) *
        (triangle f (n+1) (n+1) - (Complex.normSq (echo n a b z (2*(n+1))) : ℂ)) := by
  have h : triangle f (n+1) (n+1) =
      (a:ℂ)^2 * conj (echo n a b z (2*(n+1))) := by
    rw [c.triangles,two_mul,pow_two,← LateSign.return_value n a b z]
    rfl
  rw [balanced c (by omega),step c.law.norm z p e,map_mul,h,Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_mul,Complex.ofReal_pow]
  have v := returnPair c.law.norm c.law.unit (show k < n+1 by omega)
  have y := adjacent c.law.norm z p (show i < n+1 by omega)
  linear_combination
    echo n a b z (2*(n+1)-i) * echo n a b z (i+(n+1)) *
      conj (echo n a b z (2*(n+1))) * v +
    (factor a b k : ℂ) * conj (echo n a b z (2*(n+1))) * y

theorem signal (c : Coordinates f n w a b z) (p : 0 < i) (e : i+k < n+1) :
    (SignWindow.lag f (2*(n+1)-i) * SignWindow.lag f (n+1+(i+k)) *
      conj (SignWindow.lag f (2*(n+1)) * SignWindow.lag f (n+1+k))).im =
    b^2 * factor a b k * (triangle f (n+1) (n+1)).im := by
  rw [splitProduct c p e,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_im,Complex.ofReal_im,sub_zero,zero_mul,add_zero]

end ClockNetwork.FourDates
end

-- ClockFourDatesBridge.lean

/-!
Exactly how much of the triangle survives when there is one off-center date on each side. The cycle vanishes if a step between the internal dates is too short.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

def span (s t i j : ℕ) : Fin 4 → ℕ := ![s,s+i,s+2*t,s+(t+j)]

def scale (a b : ℝ) (i j : ℕ) : ℝ :=
  if j < i then 0 else b^2*|factor a b (j-i)|

theorem small (h : a^2+b^2=1) (i j : ℕ) : scale a b i j ∈ Set.Icc 0 1 := by
  unfold scale
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨by positivity,mul_le_one₀ (by nlinarith [sq_nonneg a])
    (abs_nonneg _) (bounded h _)⟩

theorem product (u : Orbit f) (p : i < t) (s j : ℕ) :
    loopValue cross (f ∘ span s t i j) =
      (SignWindow.lag f (2*t-i)*SignWindow.lag f (t+j))*
        conj (SignWindow.lag f (2*t)*dot (f i) (f (t+j))) := by
  rw [four]
  change (dot (f (s+i)) (f (s+2*t))*dot (f s) (f (s+(t+j)))) *
    conj (dot (f s) (f (s+2*t))*dot (f (s+i)) (f (s+(t+j)))) = _
  rw [u.shift,SignWindow.stationary u,SignWindow.stationary u,u.shift,
    show dot (f i) (f (2*t)) = SignWindow.lag f (2*t-i) by
      simpa only [show i+(2*t-i)=2*t by omega] using SignWindow.stationary u i (2*t-i)]

theorem crossing (c : Coordinates f n w a b z) (q : Gap f (n+1))
    (p : 0 < i) (h : i < n+1) (e : j < n+1) (s : ℕ) :
    amplitude (f ∘ span s (n+1) i j) cross =
      scale a b i j * |(triangle f (n+1) (n+1)).im| := by
  rw [SparseCycle.amplitude,product c.source h,scale]
  rcases lt_or_ge j i with r|r
  · rw [if_pos r,LastWindow.quiet c.source q (by omega : i < n+1+j)
      (by omega),mul_zero,map_zero,mul_zero,Complex.zero_im,abs_zero,zero_mul]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r
  have y : dot (f i) (f (n+1+(i+k))) = SignWindow.lag f (n+1+k) := by
    rw [show n+1+(i+k)=i+(n+1+k) by omega,SignWindow.stationary c.source]
  rw [if_neg (by omega),Nat.add_sub_cancel_left,y,signal c p e,abs_mul,abs_mul,abs_of_nonneg
      (sq_nonneg b)]

end ClockNetwork.FourDates
end

-- ClockFourDatesValue.lean

/-!
A score certificate remains valid after an arbitrary isometric embedding. This permits simultaneous use for the logical clock and for its stationary realization.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

open FrameShell (Iso)
open ShellSign (record)
variable {Y : Type} [Fintype Y] {E : Matrix Y X ℂ} {v : ℝ}

def Value (F G : Fin 4 → X → ℂ) (v : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (E : Matrix Y X ℂ), Iso E → Best (record E F) (record E G) v

theorem Value.original (h : Value F G v) : Best F G v := by
  have a : Iso (1 : Mat X) := by rw [FrameShell.Iso,Matrix.conjTranspose_one,Matrix.one_mul]
  have y (r : Fin 4 → X → ℂ) : ShellSign.record (1 : Mat X) r = r := by
    funext j
    exact Matrix.one_mulVec _
  have b := h X (1 : Mat X) a
  rw [y F,y G] at b
  exact b

theorem zero (h : RayFrame.Same F G) : Value F G (1/2) := by
  intro Y _ E k
  obtain ⟨M,m,r⟩ := RayFrame.blind (record E F) (record E G)
  refine ⟨⟨_,m,fun U _ => r U⟩,fun N _ => ?_⟩
  have b : FrameShell.Shell E (fun _ => 0) 0 := fun _ _ _ => rfl
  obtain ⟨U,u,y⟩ := ShellSign.adverse k b h N
  exact ⟨_,u.1,y⟩

theorem mirrored (e : Iso E) (k : Mirror F G) : Mirror (record E F) (record E G) :=
  fun i j => by simp only [ShellSign.record,ShellSign.inner e,k i j]

theorem isolated (e : Iso E) (h : Isolated F p) : Isolated (record E F) p :=
  ⟨h.distinct,fun k a b => by rw [ShellSign.loop e]; exact h.only k a b⟩

theorem triangleValue (u : Normal F) (y : Normal G) (r : Mirror F G)
    (h : Isolated (F ∘ σ) turn) :
    Value F G (1/2+amplitude (F ∘ σ) turn/Real.sqrt 3) := by
  intro Y _ E k
  have a : Isolated (record E F ∘ σ) turn := isolated k h
  have b := SparseCycle.three_ports (ShellSign.normal k u) (ShellSign.normal k y)
    (mirrored k r) σ a cubic
  have w : record E F ∘ σ = record E (F ∘ σ) := rfl
  rw [w,SparseCycle.amplitude,ShellSign.loop k] at b
  exact b

theorem squareValue (u : Normal F) (y : Normal G) (r : Mirror F G)
    (h : Isolated (F ∘ σ) cross) :
    Value F G (1/2+amplitude (F ∘ σ) cross/2) := by
  intro Y _ E k
  have a : Isolated (record E F ∘ σ) cross := isolated k h
  have b := SparseCycle.four_ports (ShellSign.normal k u) (ShellSign.normal k y)
    (mirrored k r) σ a quartic
  have w : record E F ∘ σ = record E (F ∘ σ) := rfl
  rw [w,SparseCycle.amplitude,ShellSign.loop k] at b
  exact b

end ClockNetwork.FourDates
end

-- ClockFourDatesScore.lean

/-!
An explicit probability for a window with both endpoints. The additional coefficient depends only on the return probability and the distance between the two internal dates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

open FrameShell (Iso)
open ShellSign (record)
variable {Y : Type} [Fintype Y] {E : Matrix Y X ℂ} {v : ℝ}

def mass (f : ℕ → X → ℂ) (t : ℕ) := ‖SignWindow.lag f t‖^2
def radius (f : ℕ → X → ℂ) (t : ℕ) := |(triangle f t t).im|
def center (f : ℕ → X → ℂ) (t : ℕ) := 1/2 + radius f t / Real.sqrt 3

def ratio (r : ℝ) (t i j : ℕ) :=
  if j < t+i then 0 else if j=t+i then 1-r else (1-r)^2*r^(j-(t+i)-1)

def score (f : ℕ → X → ℂ) (t i j : ℕ) :=
  if i=t ∨ j=t then center f t else 1/2 + ratio (mass f t) t i j * radius f t / 2

theorem ratio_eq (c : Coordinates f n w a b z) (p : 0 < i) (j : ℕ) :
    ratio (mass f (n+1)) (n+1) i j = scale a b i (j-(n+1)) := by
  have y : 1-a^2=b^2 := by linarith [c.law.norm]
  rw [ratio,mass,← c.first,scale]
  rcases lt_trichotomy j (n+1+i) with h|h|h
  · rw [if_pos h,if_pos (by omega)]
  · rw [if_neg (by omega),if_pos h,if_neg (by omega),
      show j-(n+1)-i=0 by omega,factor,abs_one,mul_one,y]
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show j-(n+1)-i ≠ 0 by omega)
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),e,factor,
    abs_mul,abs_neg,abs_of_nonneg (sq_nonneg b),abs_of_nonneg (by positivity),y,
    show j-(n+1+i)-1=k by omega]
  ring

theorem below {R S : ℝ} (k : R ≤ 1) (p : 0 < S) : 1/2 + R*S/2 < 1/2+S/Real.sqrt 3 := by
  have y : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact add_lt_add_left ((div_le_div_of_nonneg_right
    (mul_le_of_le_one_left p.le k) (by norm_num : (0:ℝ) ≤ 2)).trans_lt
      (div_lt_div_of_pos_left p (by positivity) y)) _

theorem equality (c : Coordinates f n w a b z) (q : Witness f (n+1)) (p : 0 < i) (j : ℕ) :
    score f (n+1) i j ≤ center f (n+1) ∧
      (score f (n+1) i j = center f (n+1) ↔ i=n+1 ∨ j=n+1) := by
  have e := ratio_eq c p j
  have k := below (e.le.trans (small c.law.norm i (j-(n+1))).2) (abs_pos.mpr q.2)
  unfold score
  split
  · exact ⟨le_rfl,iff_of_true rfl (by assumption)⟩
  exact ⟨k.le,iff_of_false k.ne (by assumption)⟩

end ClockNetwork.FourDates
end

-- ClockFourDatesLayouts.lean

/-!
Attach a fourth label to a triangle or split the ports into two orthogonal pairs. The formulas work for every port labelling and every common start.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

open FrameShell (Iso)
open ShellSign (record)
variable {Y : Type} [Fintype Y] {E : Matrix Y X ℂ} {v : ℝ}

def earlier : Equiv.Perm (Fin 4) where
  toFun := ![0,2,3,1]
  invFun := ![0,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def later : Equiv.Perm (Fin 4) where
  toFun := ![3,1,0,2]
  invFun := ![2,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def sides : Equiv.Perm (Fin 4) where
  toFun := ![0,1,3,2]
  invFun := ![0,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem rear {i j : ℕ} (u : Orbit f) (q : Gap f t) (p : i < j) (a : j < i+t) :
    dot (f j) (f i) = 0 := by
  rw [← dual (f i) (f j),LastWindow.quiet u q p a,map_zero]

theorem append (u : Orbit f) (y : Orbit g) (m : Mirror f g)
    (h : r ∘ σ = ![i,j,k,l]) (e : dot (f i) (f l)=0) (w : dot (f j) (f l)=0) :
    Value (f ∘ r) (g ∘ r) (LastSignal.success f i j k) := by
  have a : Normal (f ∘ r) := fun i => u.normal _
  have b : Normal (g ∘ r) := fun i => y.normal _
  have c : Mirror (f ∘ r) (g ∘ r) := fun i j => m _ _
  have v : Isolated ((f ∘ r) ∘ σ) turn := by
    rw [Function.comp_assoc,h]
    exact dangling (F:=f ∘ ![i,j,k,l]) e w
  have z := triangleValue a b c v
  have n : Normal ((f ∘ r) ∘ σ) := fun i => u.normal _
  rw [SparseCycle.amplitude,three n,Function.comp_assoc,h] at z
  exact z

theorem opposite (c : Coordinates f n w a b z) (y : Orbit g) (m : Mirror f g)
    (q : Gap f (n+1)) (h : r ∘ σ = span s (n+1) i j)
    (pi : 0 < i) (hi : i < n+1) (pj : 0 < j) (hj : j < n+1) :
    Value (f ∘ r) (g ∘ r) (score f (n+1) i (n+1+j)) := by
  have u := c.source
  have a₁ : Normal (f ∘ r) := fun i => u.normal _
  have b₁ : Normal (g ∘ r) := fun i => y.normal _
  have c₁ : Mirror (f ∘ r) (g ∘ r) := fun i j => m _ _
  have v : Isolated ((f ∘ r) ∘ σ) cross := by
    rw [Function.comp_assoc,h]
    apply alternating
    · exact LastWindow.quiet (i:=s) (j:=s+i) u q (by omega : s < s+i) (by omega)
    · exact rear (i:=s+(n+1+j)) (j:=s+2*(n+1)) u q (by omega : s+(n+1+j) < s+2*(n+1)) (by omega)
  have t := squareValue a₁ b₁ c₁ v
  rw [Function.comp_assoc,h,crossing c q pi hi hj] at t
  rw [score,if_neg (by omega),ratio_eq c pi,Nat.add_sub_cancel_left]
  exact t

end ClockNetwork.FourDates
end

-- ClockFourDatesEndpoints.lean

/-!
Sort the two internal dates relative to the midpoint. Dates in the same half give a triangle and a fourth label, and dates on opposite sides give an alternating cycle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

open FrameShell (Iso)
open ShellSign (record)
variable {Y : Type} [Fintype Y] {E : Matrix Y X ℂ} {v : ℝ}

theorem single (u : Orbit f) (q : Gap f t) (p : 0 < i) (e : i < 2*t) (s : ℕ) :
    LastSignal.success f s (s+i) (s+2*t) = if i=t then center f t else 1/2 := by
  rw [LastSignal.success,LastSignal.ordered u q (by omega) (s:=s) le_rfl
      (by omega) (by omega) le_rfl]
  by_cases h : i=t
  · rw [if_pos h,if_pos (by unfold LastSignal.Covers;omega)]
    rfl
  rw [if_neg h,if_neg (by unfold LastSignal.Covers;omega),zero_div,add_zero]

theorem endpoints (c : Coordinates f n w a b z) (y : Orbit g) (m : Mirror f g)
    (q : Gap f (n+1)) (h : r ∘ σ = ![s,s+i,s+j,s+2*(n+1)])
    (p : 0 < i) (e : i < j) (l : j < 2*(n+1)) :
    Value (f ∘ r) (g ∘ r) (score f (n+1) i j) := by
  have u := c.source
  by_cases d : j ≤ n+1
  · have v : r ∘ (σ * earlier) = ![s,s+j,s+2*(n+1),s+i] := by
      change (r ∘ σ) ∘ earlier = _
      rw [h]
      funext k; fin_cases k <;> rfl
    have a₁ := append u y m v (LastWindow.quiet u q (by omega) (by omega))
      (rear u q (by omega) (by omega))
    rw [single u q (by omega) l] at a₁
    rw [score]
    by_cases g : j=n+1
    · rw [if_pos (by omega)]
      rwa [if_pos g] at a₁
    rw [if_neg (by omega),ratio,if_pos (by omega),zero_mul,zero_div,add_zero]
    rwa [if_neg g] at a₁
  by_cases d' : n+1 ≤ i
  · have v : r ∘ (σ * later) = ![s+2*(n+1),s+i,s,s+j] := by
      change (r ∘ σ) ∘ later = _
      rw [h]
      funext k; fin_cases k <;> rfl
    have a₁ := append u y m v (rear u q (by omega) (by omega))
      (LastWindow.quiet u q (by omega) (by omega))
    have b₁ : LastSignal.success f (s+2*(n+1)) (s+i) s = LastSignal.success f s (s+i) (s+2*(n+1)) := by
      rw [LastSignal.success,LastSignal.success,LastSignal.swap,LastSignal.rotate,LastSignal.rotate]
    rw [b₁,single u q p (by omega)] at a₁
    rw [score]
    by_cases g : i=n+1
    · rw [if_pos (by omega)]
      rwa [if_pos g] at a₁
    rw [if_neg (by omega),ratio,if_pos (by omega),zero_mul,zero_div,add_zero]
    rwa [if_neg g] at a₁
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n+1 ≤ j)
  have v : r ∘ (σ * sides) = span s (n+1) i j := by
    change (r ∘ σ) ∘ sides = _
    rw [h]
    funext k; fin_cases k <;> rfl
  exact opposite c y m q v p (by omega) (by omega) (by omega)

end ClockNetwork.FourDates
end

-- ClockFourDatesCalendar.lean

/-!
The prediction for a labelled set of four distinct dates is independent of port order. Omitting either endpoint gives chance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

open FrameShell (Iso)
open ShellSign (record)
variable {Y : Type} [Fintype Y] {E : Matrix Y X ℂ} {v : ℝ}

def Inside (r : Fin 4 → ℕ) (s t : ℕ) : Prop :=
  Function.Injective r ∧ ∀ i, r i ∈ Set.Icc s (s+2*t)

def date (r : Fin 4 → ℕ) := r ∘ Tuple.sort r

def Covers (r : Fin 4 → ℕ) (s t : ℕ) :=
  s ∈ Set.range r ∧ (s+t) ∈ Set.range r ∧ (s+2*t) ∈ Set.range r

def prediction (f : ℕ → X → ℂ) (r : Fin 4 → ℕ) (s t : ℕ) :=
  if date r 0=s ∧ date r 3=s+2*t then score f t (date r 1-s) (date r 2-s) else 1/2

theorem Inside.strict (h : Inside r s t) : StrictMono (date r) :=
  (Tuple.monotone_sort r).strictMono_of_injective (h.1.comp (Tuple.sort r).injective)

theorem ranks (h : Inside r s t) :
    s ≤ date r 0 ∧ date r 0 < date r 1 ∧ date r 1 < date r 2 ∧ date r 2 < date r 3 ∧
    date r 3 ≤ s+2*t :=
  ⟨(h.2 _).1,h.strict (by decide),h.strict (by decide),h.strict (by decide),(h.2 _).2⟩

theorem bounds (h : Inside r s t) (i : Fin 4) : date r 0 ≤ r i ∧ r i ≤ date r 3 := by
  obtain ⟨k,rfl⟩ := (Tuple.sort r).surjective i
  exact ⟨h.strict.monotone (by omega : 0 ≤ k),h.strict.monotone (by omega : k ≤ 3)⟩

theorem coverage (h : Inside r s t) :
    Covers r s t ↔ (date r 0=s ∧ date r 3=s+2*t) ∧
    (date r 1-s=t ∨ date r 2-s=t) := by
  obtain ⟨a,b,c,d,e⟩ := ranks h
  constructor
  · rintro ⟨⟨i,g⟩,⟨j,k⟩,⟨l,m⟩⟩
    have y := (bounds h i).1
    have z := (bounds h l).2
    refine ⟨⟨by omega,by omega⟩,?_⟩
    obtain ⟨u,rfl⟩ := (Tuple.sort r).surjective j
    change date r u=s+t at k
    fin_cases u
    · change date r 0 = s+t at k; omega
    · change date r 1 = s+t at k; omega
    · change date r 2 = s+t at k; omega
    · change date r 3 = s+t at k; omega
  rintro ⟨⟨g,k⟩,u⟩
  refine ⟨⟨_,g⟩,?_,⟨_,k⟩⟩
  rcases u with u|u
  · exact ⟨_,show date r 1 = s+t by omega⟩
  exact ⟨_,show date r 2 = s+t by omega⟩

theorem omitted (u : Orbit f) (y : Orbit g) (q : Delayed f g t) (h : Inside r s t)
    (e : ¬(date r 0=s ∧ date r 3=s+2*t)) : Value (f ∘ r) (g ∘ r) (1/2) := by
  obtain ⟨a,b,c,d,j⟩ := ranks h
  have k (i : Fin 4) := bounds h i
  have p : ∀ i, r i - date r 0 < 2*t := fun i => by have := k i; omega
  have l (f : ℕ → X → ℂ) : (fun i => f (date r 0+(r i-date r 0))) = f ∘ r :=
    funext fun i => congrArg f (Nat.add_sub_of_le (k i).1)
  have v := LastWindow.align_prefix u y q.1 _ p (date r 0)
  rw [l,l] at v
  exact zero v

end ClockNetwork.FourDates
end

-- ClockFourDatesResult.lean

/-!
Four distinct readings never beat the best triple in a shortest informative window. The exact score reaches the triple optimum precisely when all three central dates occur.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

open FrameShell (Iso)
open ShellSign (record)
variable {Y : Type} [Fintype Y] {E : Matrix Y X ℂ} {v : ℝ}

theorem all (u : Orbit f) (y : Orbit g) (m : Mirror f g) (p : 0 < t)
    (k : Fintype.card X ≤ t+1) (q : Delayed f g t) (h : Inside r s t) :
    Value (f ∘ r) (g ∘ r) (prediction f r s t) ∧
    prediction f r s t ≤ center f t ∧ (prediction f r s t = center f t ↔ Covers r s t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have w := (LastWindow.classification u y m k p).mp q
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model u k w.1
  rw [prediction,coverage h]
  split
  next e =>
    obtain ⟨a,b,d,l,i⟩ := ranks h
    have v : r ∘ Tuple.sort r =
        ![s,s+(date r 1-s),s+(date r 2-s),s+2*(n+1)] := by
      change date r = _
      rw [Nat.add_sub_of_le (by omega : s ≤ date r 1),Nat.add_sub_of_le (by omega : s ≤ date r 2)]
      funext j
      fin_cases j
      exacts [e.1,rfl,rfl,e.2]
    rw [and_iff_right e]
    exact ⟨endpoints c y m w.1 v (by omega) (by omega) (by omega), equality c w (by omega) _⟩
  next e =>
    have d : 1/2 < center f (n+1) :=
      lt_add_of_pos_right _ (div_pos (abs_pos.mpr w.2) (by positivity))
    exact ⟨omitted u y q h e,d.le,iff_of_false d.ne (fun l => e l.1)⟩

theorem clock (u : BasisChange U) (e : dot x x = 1)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d)
    (q : ∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m)
    (h : Inside r s (d-1)) :
    let f := SignWindow.run U x
    let g := SignWindow.run Uᴴ x
    let t := d-1
    Best (f ∘ r) (g ∘ r) (prediction f r s t) ∧
      prediction f r s t ≤ center f t ∧ (prediction f r s t = center f t ↔ Covers r s t) := by
  have b := SignWindow.clock u e
  have a := SignWindow.opposite u e
  have l := (LastWindow.cutoff b a (t:=d-1)).mpr (by rw [show 2*(d-1)+1=2*d-1 by omega];exact q)
  have z := all b a (SignWindow.mirror u e) (by omega) (by omega) l h
  exact ⟨z.1.original,z.2⟩

end ClockNetwork.FourDates
end
