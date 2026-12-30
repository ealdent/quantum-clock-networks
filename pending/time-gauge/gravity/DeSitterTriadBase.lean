import DeSitterPhysical

/-! # Three distinct tensor sites with exactly conserved lattice momentum -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)


structure Triad where
  a : Site
  b : Site
  d : Site
  ab : a.1 ≠ b.1
  ad : a.1 ≠ d.1
  bd : b.1 ≠ d.1
  sum : a.1.val + b.1.val = d.1.val

namespace Triad
variable (g : Triad) (e : Catalog) (c t : ℝ)

def support : Finset Site := {g.a,g.b,g.d}
def i := e.symm g.a
def j := e.symm g.b
def l := e.symm g.d

theorem ij : g.i e ≠ g.j e := fun h =>
  g.ab (congrArg Prod.fst (e.symm.injective h))
theorem il : g.i e ≠ g.l e := fun h =>
  g.ad (congrArg Prod.fst (e.symm.injective h))
theorem jl : g.j e ≠ g.l e := fun h =>
  g.bd (congrArg Prod.fst (e.symm.injective h))

def active : Finset ℕ := {g.i e,g.j e,g.l e}

def pattern : Pattern := Finsupp.onFinset (g.active e)
    (fun n => if n ∈ g.active e then (if n = g.l e then (0,1) else (1,0)) else 0)
    (by intro n h; by_contra hn; simp only [if_neg hn,ne_eq,not_true_eq_false] at h)

theorem pattern_at (n : ℕ) : g.pattern e n =
    if n ∈ g.active e then (if n = g.l e then (0,1) else (1,0)) else 0 := rfl

theorem pattern_i : g.pattern e (g.i e) = (1,0) := by
  simp [pattern_at,active,g.il e]

theorem pattern_j : g.pattern e (g.j e) = (1,0) := by
  simp [pattern_at,active,g.jl e]

theorem pattern_l : g.pattern e (g.l e) = (0,1) := by
  simp [pattern_at,active]

theorem pattern_support : (g.pattern e).support = g.active e := by
  ext n
  rw [Finsupp.mem_support_iff,pattern_at]
  split_ifs <;> simp_all only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,ne_eq,
    not_true_eq_false,one_ne_zero,not_false_eq_true,and_false,false_and]

theorem pattern_sites : (g.pattern e).support.image e = g.support := by
  rw [pattern_support]
  simp [active,support,i,j,l]

theorem balanced : momentum e (g.pattern e) = 0 := by
  funext r
  have hs : g.i e ∉ ({g.j e,g.l e} : Finset ℕ) := by simp [g.ij e,g.il e]
  rw [momentum,pattern_support,active,Finset.sum_insert hs,Finset.sum_pair (g.jl e)]
  simp only [weight,pattern_i,pattern_j,pattern_l]
  have h := congrFun g.sum r
  simp only [Pi.add_apply] at h
  simp [i,j,l]
  omega

def label : Balanced e := ⟨g.pattern e,g.balanced e⟩

def excited : fixed e := onFixed e c t (ket e (g.label e))

theorem excited_val :
    (g.excited e c t).val = prepare e c t (vector (g.pattern e)) := rfl

theorem unit : ‖g.excited e c t‖ = 1 := by
  rw [excited,LinearIsometryEquiv.norm_map]
  exact (Torus.orthonormal e).1 _

theorem evolves (s : ℝ) : evolution e c s t (g.excited e c s) = g.excited e c t := by
  rw [evolution,Product.between,LinearIsometryEquiv.trans_apply,excited,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem orthonormal {ι : Type} (f : ι → Triad)
    (h : Function.Injective (fun n => (f n).support)) :
    Orthonormal ℂ (fun n => (f n).excited e c t) := by
  have hi : Function.Injective (fun n => (f n).label e) := by
    intro m n he
    have hp : (f m).pattern e = (f n).pattern e := congrArg Subtype.val he
    apply h
    dsimp only
    rw [← pattern_sites _ e,hp,pattern_sites]
  classical
  rw [orthonormal_iff_ite]
  intro m n
  simp only [excited,LinearIsometryEquiv.inner_map_map]
  exact orthonormal_iff_ite.mp ((Torus.orthonormal e).comp _ hi) m n

theorem bessel {ι : Type} (f : ι → Triad) (h : Function.Injective (fun n => (f n).support))
    (x : fixed e) :
    Summable (fun n => ‖⟪(f n).excited e c t,x⟫_ℂ‖^2) ∧
      (∑' n, ‖⟪(f n).excited e c t,x⟫_ℂ‖^2) ≤ ‖x‖^2 :=
  ⟨(orthonormal e c t f h).inner_products_summable x,
    (orthonormal e c t f h).tsum_inner_products_le x⟩

#print axioms balanced
#print axioms unit
#print axioms evolves
#print axioms orthonormal
#print axioms bessel
end Triad

end ADM.Quantum.HJ.Flow.DeSitter.Torus
