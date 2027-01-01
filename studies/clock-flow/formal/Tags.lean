import ClockFlow.Match

/-! A nonzero overlap on every pair makes the mask injective. The
unknown blocks are arbitrary linear maps on the unseen system. -/
noncomputable section
namespace ClockFlow.Tag
open Finset
open scoped ComplexConjugate
variable {P I G : Type*} [AddCommGroup G] [Module ℂ G] [Fintype P] [Fintype I]
    {α : P → I → ℂ}

def gram (α : P → I → ℂ) (i j : P) := ∑ k, conj (α i k) * α j k

abbrev Blocks (P G : Type*) [AddCommGroup G] [Module ℂ G] := P → P → G →ₗ[ℂ] G

def carried {I : Type*} (L : Blocks P G) : (P → I → G) →ₗ[ℂ] (P → I → G) where
  toFun x i k := ∑ j, L i j (x j k)
  map_add' x y := by funext i k; simp [sum_add_distrib]
  map_smul' a x := by funext i k; simp [smul_sum]

def insertTag (α : P → I → ℂ) : (P → G) →ₗ[ℂ] (P → I → G) where
  toFun w i k := α i k • w i
  map_add' x y := by funext i k; simp [smul_add]
  map_smul' a x := by funext i k; exact smul_comm _ _ _

def readTag (α : P → I → ℂ) : (P → I → G) →ₗ[ℂ] (P → G) where
  toFun x i := ∑ k, conj (α i k) • x i k
  map_add' x y := by funext i; simp [smul_add,sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem masked (L : Blocks P G) (α : P → I → ℂ) (w : P → G) (i : P) :
    readTag α (carried L (insertTag α w)) i = ∑ j, gram α i j • L i j (w j) := by
  simp only [readTag,carried,insertTag,LinearMap.coe_mk,AddHom.coe_mk,
    gram,map_smul,smul_sum,smul_smul,sum_smul]
  rw [sum_comm]

theorem identify {K L : Blocks P G} (h : ∀ i j, gram α i j ≠ 0)
    (eq : ∀ w, readTag α (carried K (insertTag α w)) =
      readTag α (carried L (insertTag α w))) : K = L := by
  classical
  funext i j
  ext x
  have e := congrFun (eq (Pi.single j x)) i
  simp [masked,Pi.single_apply,apply_ite] at e
  exact (smul_right_injective _ (h i j)) e

theorem certify {R : Type*} [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ G]
    {a : Test R (P → I → G) (P → G)} {U : (P → I → G) ≃ₗ[ℂ] (P → I → G)}
    {K L : Blocks P G} (u : U.toLinearMap = carried K)
    (p : a.P = insertTag α) (d : a.D = readTag α)
    (h : ∀ i j, gram α i j ≠ 0) (matched : a.Matched (carried L)) :
    Module.finrank ℂ (LinearMap.ker (a.residual U)) = Module.finrank ℂ (P → G) ↔ K = L := by
  rw [Test.full matched,u]
  constructor
  · intro eq
    apply identify h
    intro w
    simpa only [Test.compressed,p,d,LinearMap.comp_apply] using DFunLike.congr_fun eq w
  rintro rfl
  rfl

end ClockFlow.Tag
