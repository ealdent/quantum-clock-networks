import TorusUnitaryEvolution

/-! # Splitting non-autonomous propagators with disjoint time-dependent interactions. -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Path
attribute [local instance] realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A B C : Path E} {K : E →L[ℂ] E}

theorem commutes_U (h : ∀ r, Commute (A.H r) K) (κ s t : ℝ) :
    Commute (A.U κ s t) K := by
  have h1 : A.Flow κ univ (fun r => A.U κ s r * K) := by
    intro r _
    have hd := (A.U_derivative κ s r).mul_const K
    change HasDerivAt _ (A.generator κ r * A.U κ s r * K) r at hd
    rw [mul_assoc] at hd
    exact hd
  have h2 : A.Flow κ univ (fun r => K * A.U κ s r) := by
    intro r _
    have hk : Commute (A.generator κ r) K := (h r).smul_left _
    have hd := (A.U_derivative κ s r).const_mul K
    change HasDerivAt _ (K * (A.generator κ r * A.U κ s r)) r at hd
    rw [← mul_assoc,← hk.eq,mul_assoc] at hd
    exact hd
  exact h1.unique h2 isOpen_univ convex_univ (mem_univ s)
    (by rw [A.U_self,one_mul,mul_one]) (mem_univ t)

theorem commute_two (h : ∀ r q, Commute (A.H r) (B.H q)) (κ ι s t u v : ℝ) :
    Commute (A.U κ s t) (B.U ι u v) :=
  commutes_U (fun r => (commutes_U (fun q => (h r q).symm) ι u v).symm) κ s t

theorem split_U (hs : ∀ r, C.H r = A.H r + B.H r) (hc : ∀ r q, Commute (A.H r) (B.H q))
    (κ s t : ℝ) : C.U κ s t = A.U κ s t * B.U κ s t := by
  have hp : C.Flow κ univ (fun r => A.U κ s r * B.U κ s r) := by
    intro r _
    have hd := (A.U_derivative κ s r).mul (B.U_derivative κ s r)
    change HasDerivAt _ ((A.generator κ r * A.U κ s r) * B.U κ s r +
      A.U κ s r * (B.generator κ r * B.U κ s r)) r at hd
    have hm : Commute (A.U κ s r) (B.generator κ r) :=
      (commutes_U (fun u => hc u r) κ s r).smul_right _
    have hg : C.generator κ r = A.generator κ r + B.generator κ r := by
      rw [generator,hs,smul_add]; rfl
    change HasDerivAt _ (C.generator κ r * (A.U κ s r * B.U κ s r)) r
    rw [hg,add_mul,← mul_assoc,← mul_assoc (B.generator κ r),← hm.eq,mul_assoc (A.U κ s r)]
    exact hd
  exact (C.U_flow κ s).unique hp isOpen_univ convex_univ (mem_univ s)
    (by simp) (mem_univ t)

theorem split_evolve (hs : ∀ r, C.H r = A.H r + B.H r)
    (hc : ∀ r q, Commute (A.H r) (B.H q)) (κ s t : ℝ) (x : E) :
    C.evolve κ s t x = A.evolve κ s t (B.evolve κ s t x) := by
  rw [evolve_apply,split_U hs hc]
  rfl

theorem swap_evolve (hc : ∀ r q, Commute (A.H r) (B.H q)) (κ ι s t u v : ℝ) (x : E) :
    A.evolve κ s t (B.evolve ι u v x) = B.evolve ι u v (A.evolve κ s t x) :=
  congrArg (fun M : E →L[ℂ] E => M x) (commute_two hc κ ι s t u v).eq

theorem pass_evolve (h : ∀ r, Commute (A.H r) K) (κ s t : ℝ) (x : E) :
    A.evolve κ s t (K x) = K (A.evolve κ s t x) :=
  congrArg (fun M : E →L[ℂ] E => M x) (commutes_U h κ s t).eq

theorem map_evolve {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {D : Path F} (L : E →L[ℂ] F) (h : ∀ r x, L (A.H r x) = D.H r (L x))
    (κ s t : ℝ) (x : E) : L (A.evolve κ s t x) = D.evolve κ s t (L x) := by
  have hp : D.Solves κ univ (fun r => L (A.U κ s r x)) := by
    intro r hr
    rw [show D.generator κ r (L (A.U κ s r x)) = L (A.generator κ r (A.U κ s r x)) by
      rw [generator_apply,generator_apply,map_smul,h]]
    exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (A.U_solves κ s x r hr)
  simpa only [evolve_apply,U_self,ContinuousLinearMap.one_apply] using
    (D.U_unique κ s t hp).symm

#print axioms commutes_U
#print axioms commute_two
#print axioms split_U
#print axioms split_evolve
#print axioms swap_evolve
#print axioms pass_evolve
#print axioms map_evolve

end Path

end ADM.Quantum.TorusUnitary
