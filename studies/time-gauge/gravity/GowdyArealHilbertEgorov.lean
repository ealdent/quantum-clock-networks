import GowdyArealHilbertDirect

/-! # The exact conditional Heisenberg shear of the spatial mean -/
noncomputable section
namespace ADM.Gowdy.ArealHilbert
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealFree
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem pair_egorov {V W : Op E} (hinv : ∀ v, W (V v) = v) (s t u v : ℝ) (hs : s = -t) (x : Kin E) :
    pair W s (ArealFree.W u v (pair V t x)) = ArealFree.W u (v+t*u) x := by
  subst s
  change U (-t) (lift W (ArealFree.W u v (U t (lift V x)))) = _
  rw [U_lift,egorov,W_lift]
  have hw : ∀ v, W (V v) = LinearIsometryEquiv.refl ℂ E v := hinv
  rw [lift_comp hw,lift_id _ (fun y => rfl)]

theorem egorov_at (e : Sign) (l a b u v : ℝ) (x : Fibre) :
    unitary e l b a (W u v (unitary e l a b x)) = W u (v+shear e l a b*u) x := by
  have h (y : Physical.fixed) :
      waves e (time l b) (time l a) (waves e (time l a) (time l b) y) = y :=
    (waves_comp e _ _ _ y).trans (waves_self e _ y)
  exact pair_egorov h _ _ u v (shear_rev e l a b) x

theorem conjugate_ae (F : ArealSum.Family E) (a b : ℝ) (A : Op E) (x : Kin E) :
    ⇑(F.combine.U b a (lift A (F.combine.U a b x))) =ᵐ[volume]
      fun l => (F.D l).U b a (A ((F.D l).U a b (x l))) := by
  refine (F.combine_ae b a _).trans ?_
  filter_upwards [lift_ae A (F.combine.U a b x),F.combine_ae a b x] with l hl hp
  rw [hl,hp]

theorem egorov_mean (e : Sign) (a b u v : ℝ) (x : Full) :
    ⇑((dynamics e).U b a (lift (W u v) ((dynamics e).U a b x))) =ᵐ[volume]
      fun l => W u (v+shear e l a b*u) (x l) :=
  (conjugate_ae (family e) a b (W u v) x).trans
    (Eventually.of_forall fun l => egorov_at e l a b u v (x l))

#print axioms pair_egorov
#print axioms egorov_at
#print axioms conjugate_ae
#print axioms egorov_mean

end ADM.Gowdy.ArealHilbert
