import TorusReversalBase

/-! # Real isometric involution on neutral graviton Fock space -/
noncomputable section
namespace ADM.Quantum.Reversal
open TorusSpace Wheeler Filter
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite
open LatticeCharge (Site)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

theorem swap_twice (μ : AllOcc) : (μ.map swap).map swap = μ := by
  simp [Multiset.map_map]

def occ : Equiv.Perm AllOcc where
  toFun := Multiset.map swap
  invFun := Multiset.map swap
  left_inv := swap_twice
  right_inv := swap_twice

theorem occ_apply (μ : AllOcc) : occ μ = μ.map swap := rfl

@[simp] theorem occ_occ (μ : AllOcc) : occ (occ μ) = μ := swap_twice μ
@[simp] theorem occ_zero : occ 0 = 0 := rfl

@[simp] theorem component_swap (j : I) (i : AllMode) : AntiWick.Infinite.component j (swap i) = -AntiWick.Infinite.component j i := by
  rcases i with g|⟨i,b⟩
  · simp [AntiWick.Infinite.component]
  cases b <;> simp [AntiWick.Infinite.component]

@[simp] theorem momentum_occ (μ : AllOcc) : momentum (occ μ) = -momentum μ := by
  funext j
  induction μ using Multiset.induction_on with
  | empty => simp [momentum]
  | cons i μ ih =>
    simp only [momentum,occ_apply,Multiset.map_cons,Multiset.sum_cons,Pi.neg_apply,
      component_swap] at ih ⊢
    rw [ih,neg_add]

/-- All occupations, before imposing the zero-charge condition. -/
def reverseOn (x : Space) : Space :=
  ⟨fun μ => conj (x (occ μ)),by
    apply memℓp_gen
    have hs := (memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp x)
    simpa only [Function.comp_apply,Complex.norm_conj] using occ.summable_iff.mpr hs⟩

@[simp] theorem reverseOn_apply (x : Space) (μ : AllOcc) :
    reverseOn x μ = conj (x (occ μ)) := rfl

theorem reverseOn_norm (x : Space) : ‖reverseOn x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) (reverseOn x),lp.norm_eq_tsum_rpow (by norm_num) x]
  simp only [reverseOn_apply,Complex.norm_conj]
  rw [occ.tsum_eq (fun μ => ‖x μ‖ ^ (2 : ENNReal).toReal)]

@[simp] theorem reverseOn_reverseOn (x : Space) : reverseOn (reverseOn x) = x := by
  refine lp.ext (funext fun μ => ?_)
  simp

theorem reverseOn_add (x y : Space) : reverseOn (x+y) = reverseOn x + reverseOn y := by
  refine lp.ext (funext fun μ => ?_)
  exact map_add (starRingEnd ℂ) (x (occ μ)) (y (occ μ))

theorem reverseOn_smul (z : ℂ) (x : Space) : reverseOn (z • x) = conj z • reverseOn x := by
  refine lp.ext (funext fun μ => ?_)
  exact map_mul (starRingEnd ℂ) z (x (occ μ))

theorem reverseOn_inner (x y : Space) :
    ⟪reverseOn x,reverseOn y⟫_ℂ = conj ⟪x,y⟫_ℂ := by
  rw [inner_conj_symm,lp.inner_eq_tsum,lp.inner_eq_tsum,
    ← occ.tsum_eq (fun μ => ⟪y μ,x μ⟫_ℂ)]
  apply tsum_congr
  intro μ
  simp only [reverseOn_apply,RCLike.inner_apply]
  simp [mul_comm]

def flip (x : ↥neutral) : ↥neutral := ⟨reverseOn x.val,fun μ hn => by
  rw [reverseOn_apply,x.property (occ μ) (by rw [momentum_occ]; exact neg_ne_zero.mpr hn),
    map_zero]⟩

@[simp] theorem flip_flip (x : ↥neutral) : flip (flip x) = x :=
  Subtype.ext (reverseOn_reverseOn x.val)

/-- Complex antilinear, real linear. It reverses all canonical momenta and
fixes both standing positions at each polarized wave site. -/
def J : ↥neutral ≃ₗᵢ[ℝ] ↥neutral where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  map_add' x y := Subtype.ext (reverseOn_add x.val y.val)
  map_smul' r x := by
    refine Subtype.ext (lp.ext (funext fun μ => ?_))
    change conj (r • x.val (occ μ)) = r • conj (x.val (occ μ))
    rw [Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]
  norm_map' x := reverseOn_norm x.val

theorem J_apply (x : ↥neutral) (μ : AllOcc) :
    (J x).val μ = conj (x.val (occ μ)) := rfl

@[simp] theorem J_J (x : ↥neutral) : J (J x) = x := flip_flip x

theorem J_smul (z : ℂ) (x : ↥neutral) : J (z • x) = conj z • J x :=
  Subtype.ext (reverseOn_smul z x.val)

theorem J_inner (x y : ↥neutral) : ⟪J x,J y⟫_ℂ = conj ⟪x,y⟫_ℂ :=
  reverseOn_inner x.val y.val

theorem reverseOn_basis (μ : AllOcc) : reverseOn (basis AllMode μ) = basis AllMode (occ μ) := by
  refine lp.ext (funext fun ν => ?_)
  rw [reverseOn_apply,← basis_left,← basis_left (ι:=AllMode) ν,
    orthonormal_iff_ite.mp (basis AllMode).orthonormal,
    orthonormal_iff_ite.mp (basis AllMode).orthonormal]
  have h : occ ν = μ ↔ ν = occ μ := by rw [← occ.injective.eq_iff (a:=ν),occ_occ]
  simp [h,apply_ite]

theorem J_ket (μ : AllOcc) (hμ : momentum μ = 0) :
    J (ket μ hμ) = ket (occ μ) (by rw [momentum_occ,hμ,neg_zero]) :=
  Subtype.ext (reverseOn_basis μ)

@[simp] theorem J_vacuum : J vacuum = vacuum := J_ket _ _

#print axioms momentum_occ
#print axioms J_J
#print axioms J_smul
#print axioms J_inner
#print axioms J_vacuum
end ADM.Quantum.Reversal
