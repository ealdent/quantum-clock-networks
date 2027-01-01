import JetWardLimitWard

/-!
# A common domain at each cutoff

We work on an invariant, possibly incomplete, real inner product space.
Complex Hilbert domains are viewed as real spaces by taking the real
part of the inner product. No relation between different cutoffs is used.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1750000

structure Stage (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  seed : E
  H : R →ₗ[ℝ] Module.End ℝ E
  symm : ∀ f x y, ⟪H f x,y⟫_ℝ = ⟪x,H f y⟫_ℝ

namespace Stage
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Stage E)

def word : List R → E
  | [] => A.seed
  | f::xs => A.H f (word xs)

def bracket (f g : R) : Module.End ℝ E := A.H f * A.H g - A.H g * A.H f

theorem bracket_apply (f g : R) (x : E) :
    A.bracket f g x = A.H f (A.H g x) - A.H g (A.H f x) := rfl

def two : Family (Fin 2) E where
  toFun f := A.bracket (f 0) (f 1) A.seed
  map_update_add' f i a b := by
    fin_cases i <;> simp [bracket_apply,map_add] <;> abel
  map_update_smul' f i r a := by
    fin_cases i <;> simp [bracket_apply,map_smul,smul_sub]

theorem two_apply (f : Fin 2 → R) : A.two f = A.bracket (f 0) (f 1) A.seed := rfl

theorem alternating (f g : R) : A.two ![f,g] = - A.two ![g,f] := by
  simp [two_apply,bracket_apply]

def nest (f g h : R) : E := A.bracket f g (A.H h A.seed) - A.H h (A.bracket f g A.seed)

private theorem type_three_ne (i j : Fin 3) (h : i.val ≠ j.val) : i ≠ j := fun e => h (congrArg Fin.val e)

def three : Family (Fin 3) E where
  toFun v := A.nest (v 0) (v 1) (v 2)
  map_update_add' f i a b := by
    have h01 : (0:Fin 3) ≠ 1 := type_three_ne _ _ (by decide)
    have h02 : (0:Fin 3) ≠ 2 := type_three_ne _ _ (by decide)
    have h12 : (1:Fin 3) ≠ 2 := type_three_ne _ _ (by decide)
    fin_cases i <;> simp [h01,h02,h12,h01.symm,h02.symm,h12.symm,nest,bracket_apply,map_add,map_sub] <;> abel
  map_update_smul' f i r a := by
    have h01 : (0:Fin 3) ≠ 1 := type_three_ne _ _ (by decide)
    have h02 : (0:Fin 3) ≠ 2 := type_three_ne _ _ (by decide)
    have h12 : (1:Fin 3) ≠ 2 := type_three_ne _ _ (by decide)
    fin_cases i <;> simp [h01,h02,h12,h01.symm,h02.symm,h12.symm,nest,bracket_apply,map_smul,map_sub,smul_sub]

theorem three_apply (f : Fin 3 → R) : A.three f = A.nest (f 0) (f 1) (f 2) := rfl

theorem jacobi (f g h : R) : A.nest f g h = A.nest f h g - A.nest g h f := by
  simp only [nest,bracket_apply,map_sub]
  abel

theorem nest_sub (f g h k t : R) :
    A.nest f g h - A.nest f k t = A.nest f (g-k) h + A.nest f k (h-t) := by
  simp only [nest,bracket_apply,map_sub,LinearMap.sub_apply]
  abel

theorem nest_split (f g h k : R) :
    A.nest f g h = A.nest f (g-k) h + (A.nest f h k - A.nest k h f) := by
  rw [← A.jacobi f k h]
  simp only [nest,bracket_apply,map_sub,LinearMap.sub_apply]
  abel

/-- A fixed cutoff can supply the regulator Ward identities by the
infinitesimal action of a skew spatial derivative on its domain. -/
def rho (h f : R) := h * d f + (1/2:ℝ) • (d h * f)

structure SpatialAction (h : R) (D : Module.End ℝ E) : Prop where
  skew : ∀ x y, ⟪D x,y⟫_ℝ + ⟪x,D y⟫_ℝ = 0
  initial : D A.seed = 0
  mixed : ∀ f x, D (A.H f x) = A.H f (D x) + A.H (rho h f) x

variable {A} {h : R} {D : Module.End ℝ E} (e : A.SpatialAction h D)
include e

theorem SpatialAction.on_two (f : Fin 2 → R) :
    D (A.two f) = response (fun _ => 1/2) h A.two f := by
  simp [response,Fin.sum_univ_two,two_apply,bracket_apply,e.mixed,e.initial,rho,smul_sub]
  abel

theorem SpatialAction.on_three (f : Fin 3 → R) :
    D (A.three f) = response (fun _ => 1/2) h A.three f := by
  simp [response,Fin.sum_univ_succ,three_apply,nest,bracket_apply,e.mixed,e.initial,
    rho,map_add,map_sub,smul_sub]
  abel

#print axioms SpatialAction.on_two
#print axioms SpatialAction.on_three
end Stage

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
abbrev Scheme (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)] :=
  (n : ℕ) → Stage (E n)

def Covariant (A : Scheme E) : Prop :=
  ∀ (n : ℕ) (h : R), ∃ D, (A n).SpatialAction h D

theorem Covariant.two {A : Scheme E} (h : Covariant A) :
    Spatial (fun n => (A n).two) := by
  intro u _ f g
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  obtain ⟨D,e⟩ := h n u
  rw [← e.on_two,← e.on_two,e.skew]

theorem Covariant.three {A : Scheme E} (h : Covariant A) :
    Spatial (fun n => (A n).three) := by
  intro u _ f g
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  obtain ⟨D,e⟩ := h n u
  rw [← e.on_three,← e.on_three,e.skew]

#print axioms Covariant.two
#print axioms Covariant.three
end ADM.Quantum.JetWard.Regulated
