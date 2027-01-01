import TorusGravitonOpSeats

/-! # Bounded matrix units of opposite-momentum pairs -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (neutral mem_neutral momentum component)
variable {i j : Site} {r : AllOcc}

/-- Move m matched quanta to n matched quanta, preserving all spectator labels. -/
def E (i : Site) (n m : ℕ) : Space →L[ℂ] Space :=
  Fluct.E (left i) n m * Fluct.E (right i) n m

theorem E_coord (hl : left i ∉ r) (hr : right i ∉ r) (a b n m : ℕ) (x : Space) :
    E i n m x (seated (left i) (right i) a b r) =
      if a = n ∧ b = n then x (seated (left i) (right i) m m r) else 0 :=
  block_coord hl hr a b n n m x

theorem E_basis (hl : left i ∉ r) (hr : right i ∉ r) (a b n m : ℕ) :
    E i n m (basis AllMode (seated (left i) (right i) a b r)) =
      if a = m ∧ b = m then basis AllMode (seated (left i) (right i) n n r) else 0 := by
  have h (u : ℕ) : Fluct.E (left i) n m (basis AllMode (seated (left i) (right i) a u r)) =
      if a = m then basis AllMode (seated (left i) (right i) n u r) else 0 :=
    Fluct.E_basis _ _ _ _ (restWith (distinct i) hl u)
  have g : Fluct.E (right i) n m (basis AllMode (seated (left i) (right i) a b r)) =
      if b = m then basis AllMode (seated (left i) (right i) a n r) else 0 := by
    rw [seated_swap,seated_swap (left i) (right i) a n]
    exact Fluct.E_basis _ _ _ _ (restWith (distinct i).symm hr a)
  rw [E,ContinuousLinearMap.mul_apply,g]
  by_cases hb : b = m <;> simp [hb,h]

theorem E_norm (i : Site) (n m : ℕ) : ‖E i n m‖ ≤ 1 :=
  (norm_mul_le _ _).trans
    (mul_le_one₀ (Fluct.E_norm _ _ _) (norm_nonneg _) (Fluct.E_norm _ _ _))

theorem E_norm_eq_one (i : Site) (n m : ℕ) : ‖E i n m‖ = 1 := by
  have h := (E i n m).le_opNorm (basis AllMode (seated (left i) (right i) m m 0))
  rw [E_basis (by simp) (by simp),if_pos ⟨rfl,rfl⟩,(basis AllMode).orthonormal.1,
    (basis AllMode).orthonormal.1,mul_one] at h
  exact le_antisymm (E_norm i n m) h

theorem E_adjoint (i : Site) (n m : ℕ) : (E i n m).adjoint = E i m n := by
  change ((Fluct.E (left i) n m).comp (Fluct.E (right i) n m)).adjoint = block i m m n
  rw [ContinuousLinearMap.adjoint_comp,Fluct.E_adjoint,Fluct.E_adjoint,block_flip]
  rfl

theorem E_mul (i : Site) (n m a b : ℕ) :
    E i n m * E i a b = if m = a then E i n b else 0 := by
  simp only [E]
  rw [mul_assoc,← mul_assoc (Fluct.E (right i) n m),
    (slots_commute (distinct i).symm n m a b).eq,mul_assoc,
    ← mul_assoc (Fluct.E (left i) n m),Fluct.E_mul,Fluct.E_mul]
  split <;> simp

theorem E_commute (h : i ≠ j) (n m a b : ℕ) : Commute (E i n m) (E j a b) := by
  have hl : left i ≠ left j := by simp [left,h]
  have hr : right i ≠ right j := by simp [right,h]
  have hlr : left i ≠ right j := by simp [left,right]
  have hrl : right i ≠ left j := by simp [left,right]
  exact ((slots_commute hl n m a b).mul_right (slots_commute hlr n m a b)).mul_left
    ((slots_commute hrl n m a b).mul_right (slots_commute hr n m a b))

theorem seated_momentum (i : Site) (n : ℕ) (r : AllOcc) :
    momentum (seated (left i) (right i) n n r) = momentum r := by
  funext l
  simp [seated,momentum,Multiset.map_replicate,Multiset.sum_replicate,left,right,AntiWick.Infinite.component]

theorem E_preserves_neutral (i : Site) (n m : ℕ) {x : Space} (hx : x ∈ neutral) :
    E i n m x ∈ neutral := by
  intro μ hμ
  obtain ⟨a,b,r,hl,hr,rfl⟩ := seated_cover (left i) (right i) μ
  rw [E_coord hl hr]
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      apply (mem_neutral x).mp hx
      rwa [seated_momentum] at hμ ⊢
  · rfl

theorem E_vacuum (i : Site) (n m : ℕ) :
    ⟪vacuum.val,E i n m vacuum.val⟫_ℂ = if n = 0 ∧ m = 0 then 1 else 0 := by
  have hz : seated (left i) (right i) 0 0 0 = 0 := by simp [seated]
  have hv : vacuum.val = basis AllMode (seated (left i) (right i) 0 0 0) := by rw [hz]; rfl
  have he (a : ℕ) : 0 = seated (left i) (right i) a a 0 ↔ a = 0 := by
    constructor
    · intro ha
      have hu := congrArg Multiset.card ha
      simp [seated] at hu
      omega
    · rintro rfl
      exact hz.symm
  rw [hv,E_basis (by simp) (by simp)]
  by_cases hm : 0 = m
  · rw [if_pos ⟨hm,hm⟩,orthonormal_iff_ite.mp (basis AllMode).orthonormal,hz]
    simp [he,← hm]
  simp [hm,Ne.symm hm]

#print axioms E_coord
#print axioms E_basis
#print axioms E_norm
#print axioms E_norm_eq_one
#print axioms E_adjoint
#print axioms E_mul
#print axioms E_commute
#print axioms seated_momentum
#print axioms E_preserves_neutral
#print axioms E_vacuum

end ADM.Quantum.Osgood.Pair
