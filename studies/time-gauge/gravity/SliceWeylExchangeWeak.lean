import SliceWeylExchangeAlgebra

/-! # Weak analytic-vector calculus

All powers are formed on D. Bounded operators on E alone are applied to
limits, so invariance of the algebraic domain under a pulse is unnecessary. -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse.Exchange
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {A B : Module.End ℂ D}
  {z w d : ℂ} {T T' U : E →L[ℂ] E}

/-- A bounded realization of an exponential on a common algebraic domain. -/
def Series (j : D →ₗ[ℂ] E) (A : Module.End ℂ D) (z : ℂ) (T : E →L[ℂ] E) : Prop :=
  ∀ x : D, HasSum (fun n => coefficient z n • j ((A^n) x)) (T (j x))

/-- Only the first generator will require this condition. -/
def Sym (j : D →ₗ[ℂ] E) (A : Module.End ℂ D) : Prop :=
  ∀ x y : D, ⟪j (A x),j y⟫_ℂ = ⟪j x,j (A y)⟫_ℂ

theorem Sym.powers (h : Sym j A) (n : ℕ) (x y : D) :
    ⟪j ((A^n) x),j y⟫_ℂ = ⟪j x,j ((A^n) y)⟫_ℂ := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [pow_succ', Module.End.mul_apply,h _ _,ih]
    rw [pow_succ,Module.End.mul_apply]

theorem Series.right (h : Series j A z T) (v : E) (x : D) :
    HasSum (fun n => coefficient z n * ⟪v,j ((A^n) x)⟫_ℂ) ⟪v,T (j x)⟫_ℂ := by
  simpa only [innerSL_apply,inner_smul_right] using (innerSL ℂ v).hasSum (h x)

theorem Series.left (h : Series j A (conj z) T') (x : D) (v : E) :
    HasSum (fun n => coefficient z n * ⟪j ((A^n) x),v⟫_ℂ) ⟪T' (j x),v⟫_ℂ := by
  have hs := Complex.hasSum_conj'.mpr (h.right v x)
  simpa only [map_mul,coefficient,map_div₀,map_pow,map_natCast,
    starRingEnd_self_apply,inner_conj_symm] using hs

theorem Series.transpose (hd : DenseRange j) (hA : Sym j A) (h : Series j A z T)
    (h' : Series j A (conj z) T') (x : D) (v : E) :
    ⟪j x,T v⟫_ℂ = ⟪T' (j x),v⟫_ℂ := by
  have he : (fun u => ⟪j x,T u⟫_ℂ) = (fun u => ⟪T' (j x),u⟫_ℂ) := by
    apply hd.equalizer (continuous_const.inner T.continuous) (continuous_const.inner continuous_id)
    funext y
    change ⟪j x,T (j y)⟫_ℂ = ⟪T' (j x),j y⟫_ℂ
    refine (h.right (j x) y).unique ((h'.left x (j y)).congr_fun fun n => ?_)
    rw [hA.powers]
  exact congrFun he v

#print axioms Sym.powers
#print axioms Series.transpose
end ADM.Slice.Tidal.Fock.Pulse.Exchange
