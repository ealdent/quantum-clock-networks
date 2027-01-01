import LapseMatchNextProjection

/-! # Diagonal contacts force matching after a real orthogonal projection -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {l m : R} {u : Study R E}

/-- Symmetry on first readings only. -/
def Rows (u : Study R E) (l : R) : Prop :=
  ∀ p q, realPair (u.hit l p) (u.F q u.ψ.val) = realPair (u.hit l q) (u.F p u.ψ.val)

def Misses (u : Study R E) (l m : R) : Set E :=
  {x | ∃ p q, m*p = l*q ∧ x = u.velocity m p - u.velocity l q}

/-- No projection of the operators themselves or of their common domain. -/
structure Separates (J : Cut E) (u : Study R E) (l m : R) : Prop where
  tests : ∀ p, J.drop (u.F p u.ψ.val) = 0
  match_rate : ∀ p q, m*p = l*q → J.keep (u.velocity m p) = J.keep (u.velocity l q)

theorem Separates.swap {J : Cut E} (h : Separates J u l m) : Separates J u m l :=
  ⟨h.tests,fun p q hp => (h.match_rate q p hp.symm).symm⟩
end

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} {d : Cap.Density Ω} {κ : ℝ}

theorem rows (h : One.Sym u l) : Rows u l := by
  intro p q
  exact (h p ⟨u.F q u.ψ.val,u.keeps q⟩).trans (flip _ _)

theorem velocity_flip (h : One.Readout u A) (hs : Rows u l) (p q : R) :
    realPair (u.velocity l p) (u.F q u.ψ.val) = realPair (u.velocity l q) (u.F p u.ψ.val) := by
  have eq : u.F p (u.F q u.ψ.val) = u.F q (u.F p u.ψ.val) := by
    apply Lp.ext
    filter_upwards [h.action p (u.F q u.ψ.val),h.action q (u.F p u.ψ.val),
      h.action p u.ψ.val,h.action q u.ψ.val] with z hp hq ha hb
    rw [hp,hq,ha,hb,smul_comm]
  have he : realPair (u.base l p) (u.F q u.ψ.val) = realPair (u.base l q) (u.F p u.ψ.val) := by
    rw [Study.base,Study.base,One.row_move (h.action p _) (h.action p _),
      One.row_move (h.action q (u.F p u.ψ.val)) (h.action q _),eq]
  have sub (x y z : Torus.State μ F) : realPair (x-y) z = realPair x z - realPair y z :=
    by simp only [realPair,inner_sub_left,Complex.sub_re]
  rw [Study.velocity,Study.velocity,sub,sub,hs,he]

/-- Polarization uses only the diagonal weak contacts and first-row
symmetry. Multiplication of the two tested generators is never needed. -/
theorem polarized (h : One.Readout u A) (hs : Rows u l)
    (hc : Contact u d l κ) (p q : R) :
    realPair (u.velocity l p) (u.F q u.ψ.val) =
      -3/8 * κ * Cap.exposure d u.ψ.val (l*p*q) := by
  have hp := hc p
  have hq := hc q
  have hr := hc (p+q)
  rw [mixed h] at hp hq
  have dist : l*(p+q)*(p+q) = l*p*p + l*p*q + (l*p*q + l*q*q) := by ring
  rw [mixed h,add_velocity h,h.add,dist,map_add,map_add,map_add] at hr
  have add (x y z : Torus.State μ F) : realPair (x+y) z = realPair x z + realPair y z :=
    by simp only [realPair,inner_add_left,Complex.add_re]
  have add' (x y z : Torus.State μ F) : realPair x (y+z) = realPair x y + realPair x z :=
    by simp only [realPair,inner_add_right,Complex.add_re]
  rw [add,add',add',velocity_flip h hs q p] at hr
  linarith only [hp,hq,hr]

theorem misses_orthogonal (h : One.Readout u A) (sl : Rows u l) (sm : Rows u m)
    (hl : Contact u d l κ) (hm : Contact u d m κ) (r : R) :
    ∀ x ∈ Misses u l m, realPair x (u.F r u.ψ.val) = 0 := by
  rintro _ ⟨p,q,hpq,rfl⟩
  have he := polarized h sm hm p r
  rw [hpq,← polarized h sl hl q r] at he
  simp only [realPair,inner_sub_left,Complex.sub_re,sub_eq_zero]
  exact he

variable [CompleteSpace F]

theorem separate (h : One.Readout u A) (sl : Rows u l) (sm : Rows u m)
    (hl : Contact u d l κ) (hm : Contact u d m κ) :
    Separates (remove (Misses u l m)) u l m := by
  refine ⟨fun p => remove_preserves (misses_orthogonal h sl sm hl hm p),?_⟩
  intro p q hpq
  rw [← sub_eq_zero,← map_sub]
  exact remove_kills ⟨p,q,hpq,rfl⟩

#print axioms Separates.swap
#print axioms rows
#print axioms velocity_flip
#print axioms polarized
#print axioms misses_orthogonal
#print axioms separate

end ADM.LapseShell.Dual.Split
