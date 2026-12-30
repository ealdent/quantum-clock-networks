import ModularTime.Funded

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Ambient
variable {p B s : ℝ} {x q u d : I → ℝ}

def experiment (α p B : ℝ) :=
  ∃ (r : ℕ) (s : ℝ) (x d : Fin r → ℝ),
    0 < s ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, energy x s i < B) ∧
    unit d ∧ null x (pops d) ∧ cap (energy x s) d p B ∧
    Extra.setup (energy x s) (pops d) α p 2

variable {α : ℝ}

/-- In all these constructions the very operator used to realize the
mixed moments has the required ground, escape, and spectral ceiling. -/
theorem witness (a : 0 < α) (h : 0 < p) (v : p < 1)
    (k : minimumCost p < B) (u : α/p < 1/2) :
    ∃ s, 0 < s ∧ (∀ i, energy gaps s i < B) ∧
      bounded (energy gaps s) root (√p/√(1-p)) B ∧
      Extra.setup (energy gaps s) (pops root) α p 2 := by
  let b := √(α/p)
  have r := div_pos a h
  have l : 0 < b := sqrt_pos.mpr r
  have e : b^2 = α/p := sq_sqrt r.le
  obtain ⟨s,y,f,t,m⟩ := fund h v k (e.trans_lt u)
  have j := pi_pos.trans (margin h v k).1
  have g : ∀ i, 0 < energy gaps s i := by
    intro i
    fin_cases i <;> simp [gaps,energy] <;> linarith [pi_pos]
  have G := linear b s
  have E : ∑ i, root i*seed b s i = b := by simpa [mix] using G 0 (by decide)
  have o : ∑ i, (√p*root i)*(√p*root i) = p := by
    simp only [← sq,mul_pow,← mul_sum,show ∑ i, root i^2 = 1 from norm_root,mul_one,sq_sqrt h.le]
  have q := (sqrt_pos.mpr (sub_pos.mpr v)).ne'
  refine ⟨s,y,t,(equivalence (slope h v) norm_root j.le).mpr m,
    seed b s,root,√p/√(1-p),state root (√p) (√(1-p)),used _ _ f,norm_root,
    fun _ => rfl,?_,?_,fun _ => rfl,?_,nonnegative g _ _,kernel g q,
    fun i w => ?_,Extra.escape (c := seed b s) (d := root) G (leaves l y) (by decide)
      (div_ne_zero (sqrt_pos.mpr h).ne' q),compressed _ _ _⟩
  · simp only [dot,state,o]
    rw [← sq,sq_sqrt (sub_pos.mpr v).le]
    ring
  · simp only [dot,state,mul_zero,add_zero,mul_assoc,← mul_sum,E,mul_pow,sq_sqrt h.le,e,
      mul_div_cancel₀ _ h.ne']
  · simp [dot,state,o]
  rw [Extra.first (c := seed b s) (d := root) G _ w]

theorem exact_cost (a : 0 < α) (h : 0 < p) (v : p < 1) (u : α/p < 1/2) :
    experiment α p B ↔ minimumCost p < B := by
  constructor
  · rintro ⟨_,_,_,_,s,l,g,n,f,k,_⟩
    exact minimum h v s l g k n f
  intro k
  obtain ⟨s,j,y,r,t⟩ := witness a h v k u
  exact ⟨3,s,gaps,root,j,by
    intro i
    fin_cases i <;> simp [gaps,pi_pos.le],y,norm_root,cancellation,
    (equivalence (slope h v) norm_root (pi_pos.trans (margin h v k).1).le).mp r,t⟩

end Ambient

end Bandwidth

end ModularTime.Krylov
end
