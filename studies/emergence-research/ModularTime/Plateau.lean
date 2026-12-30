import ModularTime.PlateauExistence

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

def displays (W β : ℝ) :=
  ∃ (r : ℕ) (s : ℝ) (x : Fin r → ℝ) (c d : Fin r → ℂ), feasible W β s x c d

def three (W α p : ℝ) :=
  ∃ (x q : Fin 3 → ℝ), Function.Injective x ∧
    (∀ i, 0 ≤ x i ∧ x i ≤ W) ∧ (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧
    null x q ∧ ∃ s, 0 < s ∧ Extra.setup (energy x s) q α p 2

variable {W α p : ℝ}

theorem lift (h : 0 < p) (u : three W α p) : displays W (α/p) := by
  obtain ⟨x,q,_,g,_,n,k,s,t,m⟩ := u
  exact ⟨3,s,x,export_setup h t (fun i => (g i).1) (fun i => (g i).2) n k m⟩

/-- Sharp at each odd multiple of π above the first. -/
theorem odd_exact (k : odd W) (a : 0 < α) (h : 0 < p) (w : p < 1) :
    (displays W (α/p) ↔ α/p * (W+π)^2 < W^2+π^2) ∧
    (α/p * (W+π)^2 < W^2+π^2 → three W α p) := by
  have g : α/p * (W+π)^2 < W^2+π^2 → three W α p := fun t => ⟨_,_,sharp_three a h w k t⟩
  refine ⟨⟨?_,fun t => lift h (g t)⟩,g⟩
  rintro ⟨_,s,x,c,d,l,b,v,n,j,u,y,z⟩
  have r := div_pos a h
  have t := obstruction k b v l (sqrt_pos.mpr r) n j u y z
  rwa [sq_sqrt r.le] at t

theorem flat (P : Arc) (b : P.balanced) (v : P.T+P.d ≤ W) (g : W ≤ 2*P.T)
    (a : 0 < α) (h : 0 < p) (w : p < 1) :
    (displays W (α/p) ↔ α/p < P.threshold) ∧
    (α/p < P.threshold → three W α p) := by
  have m : α/p < P.threshold → three W α p := fun t => ⟨_,_,P.attains a h w b v t⟩
  refine ⟨⟨?_,fun t => lift h (m t)⟩,m⟩
  rintro ⟨_,_,_,_,_,k⟩
  exact P.necessary g (div_pos a h) k

/-- In every indicated band there is an interval longer than 2π/3 on
which increasing the allowed energy width buys no extra orthogonal signals.
The bound applies to every finite rank. Three internal levels suffice. -/
theorem plateaux (n : ℕ) (e : 1 ≤ n) :
    ∃ L U b : ℝ, (2*(n:ℝ)+1)*π < L ∧ L+2*π/3 < U ∧
      U < (2*(n:ℝ)+3)*π ∧ 0 < b ∧ b < 1 ∧
      ∀ W ∈ Set.Icc L U, ∀ α p : ℝ, 0 < α → 0 < p → p < 1 →
        (displays W (α/p) ↔ α/p < b) ∧ (α/p < b → three W α p) := by
  have j : π ≤ (n:ℝ)*π := le_mul_of_one_le_left pi_pos.le (by exact_mod_cast e)
  obtain ⟨P,k,h,r⟩ := Crossing.cross j (sin_nat_mul_pi n)
  have t := Crossing.spacing P h
  have s := P.small
  refine ⟨P.T+P.d,2*P.T,P.threshold,?_,?_,?_,P.fraction.1,P.fraction.2,
    fun _ y _ _ a v w => flat P h y.1 y.2 a v w⟩
  all_goals
    simp only [Arc.T,Arc.d,k]
    linarith [pi_pos,P.angle]

end Bandwidth

end ModularTime.Krylov
end
