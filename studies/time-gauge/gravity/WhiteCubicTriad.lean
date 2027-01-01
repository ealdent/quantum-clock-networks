import WhiteCubicLattice

/-! # Orthogonal third Hermite tests from momentum-conserving triples

Choose two disjoint frequency cubes of side n in the positive octant. Their
sum fits in a third frequency band. Every triple k,l,k+l gives one test
whose ordinary product of smears adds up to 1. -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

namespace Fourier
open DensityCov.Momentum (Label cosine sine)
open Oscillator.Approx
open Classical
variable {n : ℕ}


abbrev Cell (n : ℕ) := Fin 3 → Fin n
abbrev Triad (n : ℕ) := Cell n × Cell n

def band (r : ℕ) (x : Cell n) : Label :=
  fun i => ((x i).val : ℤ) + 1 + (r:ℤ)*n

def left (x : Triad n) := band 1 x.1
def right (x : Triad n) := band 3 x.2
def total (x : Triad n) := left x + right x

private theorem band_inj (r : ℕ) : Function.Injective (band (n:=n) r) := by
  intro x y e
  funext i
  apply Fin.ext
  have h := congrFun e i
  simp only [band,add_left_inj,Int.ofNat_inj] at h
  exact h

theorem bounds (x : Triad n) (i : Fin 3) :
    0 < left x i ∧ left x i ≤ 2*n ∧ 3*(n:ℤ) < right x i ∧ right x i ≤ 4*n ∧
    4*(n:ℤ) < total x i ∧ total x i ≤ 6*n := by
  have h := (x.1 i).isLt
  have h' := (x.2 i).isLt
  simp only [total,Pi.add_apply,left,right,band,Nat.cast_one,one_mul,Nat.cast_ofNat]
  omega

def triple (x : Triad n) (s t u : Bool) : Space :=
  embed (wick (harmonic (left x) s) (harmonic (right x) t) (harmonic (total x) u))

private theorem triple_pair (x y : Triad n) (s t u v w r : Bool) :
    ⟪triple x s t u,triple y v w r⟫_ℂ =
      if x = y ∧ v = s ∧ w = t ∧ r = u then 1/8 else 0 := by
  obtain ⟨hx,hx',ix,ix',jx,_⟩ := bounds x 0
  obtain ⟨hy,_,iy,_,jy,_⟩ := bounds y 0
  have px : 0 < right x 0 := by omega
  have py : 0 < right y 0 := by omega
  have qx : 0 < total x 0 := by omega
  have qy : 0 < total y 0 := by omega
  have e₁ : right y ≠ left x := fun e => by have := congrFun e 0; omega
  have e₂ : total y ≠ left x := fun e => by have := congrFun e 0; omega
  have e₃ : total y ≠ right x := fun e => by have := congrFun e 0; omega
  change coefficient (triple y v w r) (harmonic (left x) s)
    (harmonic (right x) t) (harmonic (total x) u) = _
  rw [triple,wick_pairing,orthogonal py hx,orthogonal qy hx,orthogonal qy px]
  simp only [e₁,e₂,e₃,false_and,if_false,zero_mul,add_zero]
  rw [orthogonal hy hx,orthogonal py px,orthogonal qy qx]
  by_cases h : x = y
  · subst y
    by_cases a : v = s
    · by_cases b : w = t
      · by_cases d : r = u <;> norm_num [a,b,d]
      · simp [a,b]
    · simp [a]
  · by_cases a : left y = left x
    · have b : right y ≠ right x := fun e =>
        h (Prod.ext (band_inj 1 a.symm) (band_inj 3 e.symm))
      simp [h,b]
    · simp [h,a]

/-- Real part of the cubic with momentum k+l-(k+l)=0. -/
def test (x : Triad n) : Space :=
  triple x false false false - triple x true true false +
    triple x true false true + triple x false true true

theorem test_pair (x y : Triad n) :
    ⟪test x,test y⟫_ℂ = if x = y then 1/2 else 0 := by
  simp only [test,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,triple_pair]
  by_cases h : x = y <;> norm_num [h]

theorem card (n : ℕ) : Fintype.card (Triad n) = n^6 := by
  simp [Triad,Cell]
  ring

#print axioms test_pair
#print axioms card
end Fourier
end ADM.Quantum.HalfFock.WhiteCubic
