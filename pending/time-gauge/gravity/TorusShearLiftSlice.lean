import TorusShearLiftOrbit

/-! # A nonzero representation of the derived shear algebra on exact vacuum data

Only the displayed subalgebra has been descended. No inner product on the
image, and no descent of the Einstein normal itself, are presumed.
-/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

open TorusAtlas (Atlas)
namespace Slice

variable {s c : ℝ} {u : Atlas s c} {r : ℝ}

/-- Genuine functions on the vacuum orbit space seen by the ADM polynomial tests. -/
def core (u : Atlas s c) (r : ℝ) : Submodule ℂ (data u r → ℂ) where
  carrier := {f | f ∈ LinearMap.range (pull u r) ∧ Matches f f}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,mf⟩ ⟨hg,mg⟩
    refine ⟨Submodule.add_mem _ hf hg,fun d e v h => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,mf d e v h,mg d e v h]
  smul_mem' := by
    rintro z f ⟨hf,mf⟩
    refine ⟨Submodule.smul_mem _ z hf,fun d e v h => ?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,mf d e v h]

abbrev Space (u : Atlas s c) (r : ℝ) := ↥(core u r)

private theorem section_exists (u : Atlas s c) (r : ℝ) :
    ∃ a : Space u r →ₗ[ℂ] Wave, ∀ x : Space u r, pull u r (a x) = x.val := by
  let T := pull u r
  obtain ⟨b,hb⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have inc : core u r ≤ LinearMap.range T := fun _ h => h.1
  exact ⟨b.comp (Submodule.inclusion inc),fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hb (Submodule.inclusion inc x))⟩

private def rep (u : Atlas s c) (r : ℝ) := (section_exists u r).choose
private theorem rep_eq (x : Space u r) : pull u r (rep u r x) = x.val :=
  (section_exists u r).choose_spec x

def down (T : Op Wave) (h : Preserves u r T) : Op (Space u r) :=
  ((pull u r).comp (T.comp (rep u r))).codRestrict (core u r) fun x =>
    ⟨⟨T (rep u r x),rfl⟩,h _ _ (by rw [rep_eq]; exact x.property.2)⟩

theorem down_rep {T : Op Wave} (h : Preserves u r T) {x : Space u r} {ψ : Wave}
    (hx : pull u r ψ = x.val) : (down T h x).val = pull u r (T ψ) := by
  exact (h (rep u r x) ψ (by rw [rep_eq,hx]; exact x.property.2)).eq

def positionOp (u : Atlas s c) (r : ℝ) (i : Fin 5) : Op (Space u r) :=
  down _ (preservesQ u r i)

def momentumOp (u : Atlas s c) (r : ℝ) (i : Fin 5) (V : Interaction) (Λ : ℝ) :
    Op (Space u r) := down _ (preservesP u r i V Λ)

theorem position_eval (i : Fin 5) (x : Space u r) (d : data u r) :
    (positionOp u r i x).val d = (d.val.2.1.1 i:ℂ) * x.val d := by
  rw [positionOp,down_rep _ (rep_eq x),pull_read,rep_eq]

theorem momentum_deriv (i : Fin 5) (V : Interaction) (Λ : ℝ) (x : Space u r) {ψ : Wave}
    (hx : pull u r ψ = x.val) (d : data u r) :
    HasDerivAt (fun t => ψ.val (u.z (TorusAtlas.line d.val (TorusAtlas.shearUnit i) 0 t)))
      (Complex.I * (momentumOp u r i V Λ x).val d) 0 := by
  rw [momentumOp,down_rep _ hx]
  exact pull_deriv d i ψ V Λ

theorem momentum_unique (i : Fin 5) (V W : Interaction) (Λ Λ' : ℝ) :
    momentumOp u r i V Λ = momentumOp u r i W Λ' := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext d
  exact mul_left_cancel₀ Complex.I_ne_zero ((momentum_deriv i V Λ x (rep_eq x) d).unique
    (momentum_deriv i W Λ' x (rep_eq x) d))

theorem down_move {X Y : Op Wave} (a : Preserves u r X) (b : Preserves u r Y)
    {x : Space u r} {ψ : Wave} (hx : pull u r ψ = x.val) :
    (move (down X a) (down Y b) x).val = pull u r (move X Y ψ) := by
  rw [move_apply,Submodule.coe_smul_of_tower,Submodule.coe_sub,
    down_rep a (down_rep b hx).symm,down_rep b (down_rep a hx).symm,
    move_apply,map_smul,map_sub]

theorem ccr (u : Atlas s c) (r : ℝ) (i j : Fin 5) (V : Interaction) (Λ : ℝ) :
    move (momentumOp u r i V Λ) (positionOp u r j) = if i = j then 1 else 0 := by
  have m : MetricRule wavePositions (normalOp V Λ) detOp positions := actual_rule V Λ
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [momentumOp,positionOp,down_move _ _ (rep_eq x),m.sharp]
  split <;> simp [rep_eq]

def one (u : Atlas s c) (r : ℝ) : Space u r :=
  ⟨pull u r seed,⟨seed,rfl⟩,fun _ _ _ _ => (seed_apply _).trans (seed_apply _).symm⟩

theorem one_ne (u : Atlas s c) : one u s ≠ 0 := by
  have h := u.near.self_of_nhds
  let d : data u s := ⟨(s,0,0),h,rfl,u.diagonal h⟩
  intro hz
  have e := congrFun (congrArg Subtype.val hz) d
  change seed.val (u.z d.val) = 0 at e
  rw [seed_apply] at e
  exact one_ne_zero e

theorem polynomial (u : Atlas s c) (r : ℝ) (i : Fin 5) (V : Interaction) (Λ : ℝ)
    (p : Polynomial ℂ) :
    move (momentumOp u r i V Λ) (Polynomial.aeval (positionOp u r i) p) =
      Polynomial.aeval (positionOp u r i) (Polynomial.derivative p) :=
  polynomial_rate (by rw [ccr,if_pos rfl]) p

#print axioms down_rep
#print axioms down_move
#print axioms momentum_deriv
#print axioms momentum_unique
#print axioms ccr
#print axioms one_ne
#print axioms polynomial
end Slice

end ADM.Quantum.ShearLift
