import DeSitterPhysicalFixed

/-! # Continuous two-quadrature preparation and exact covariance -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

variable (e : Catalog) (c : ℝ)

def column (t : ℝ) (i : ℕ) := DeSitter.column enumeration c t (single e i)
def one (t : ℝ) (i : ℕ) := DeSitter.plane enumeration c t (single e i)
def two (t : ℝ) (i : ℕ) := Weyl.pair (one e c t i) (one e c t i)

theorem column_eq (t : ℝ) (i : ℕ) : column e c t i = frame 1 c (k e i) t := by
  rw [column,DeSitter.column,single_freq]

theorem column_det (t : ℝ) (i : ℕ) : (column e c t i).det = 1 :=
  DeSitter.column_det _ _ _ _

theorem two_overlap (t : ℝ) (i : ℕ) :
    ⟪Position₂.h.val,two e c t i Position₂.h.val⟫_ℂ =
      ((1/‖(column e c t i).alpha‖ : ℝ) : ℂ) :=
  Weyl.pair_U_overlap _ (column_det e c t i)

theorem allowed (t : ℝ) : Product.Restricted Position₂.h (two e c t) := by
  apply Product.Restricted.of_overlap _ (two_overlap e c t) (fun _ => one_div_nonneg.mpr (norm_nonneg _))
  apply (Weyl.pair_deficit_iff _ (column_det e c t)).mpr
  simp only [column_eq]
  exact (square_iff e (fun k => frame 1 c k t)).mp (frame_square c t)

theorem two_continuous (i : ℕ) (w : Weyl.H₂) :
    Continuous (fun t => two e c t i w) :=
  Weyl.pair_continuous (A := fun t => one e c t i) (B := fun t => one e c t i)
    (plane_continuous enumeration c (single e i)) (plane_continuous enumeration c (single e i)) w

theorem two_bound (t : ℝ) :
    ∃ D : ℕ → ℝ, Summable D ∧
      ∀ᶠ v in 𝓝 t, ∀ i, Product.deficit Position₂.h (two e c v) i ≤ D i := by
  obtain ⟨D,hD,hb⟩ := tail_bound enumeration c t
  refine ⟨_,(hD.comp_injective (single_injective e)).mul_left (2:ℝ),?_⟩
  filter_upwards [hb] with v hv
  intro i
  specialize hv (single e i)
  rw [Product.deficit,Product.overlap,DeSitter.plane,Fock.overlap_eq,Complex.ofReal_re] at hv
  change 1 - Weyl.weight (column e c v i) ≤ D (single e i) at hv
  rw [Product.deficit,Product.overlap,two_overlap,Complex.ofReal_re]
  have he : Weyl.weight (column e c v i)^2 = 1/‖(column e c v i).alpha‖ :=
    Real.sq_sqrt (one_div_nonneg.mpr (norm_nonneg _))
  change 1 - 1/‖(column e c v i).alpha‖ ≤ 2 * D (single e i)
  nlinarith only [hv,he,sq_nonneg (1 - Weyl.weight (column e c v i))]

def prepare (t : ℝ) : Op := Product.implement Position₂.h _ (allowed e c t)

theorem prepare_continuous (x : Space) : Continuous (fun t => prepare e c t x) :=
  Product.implement_continuous _ (two e c) (allowed e c) (two_continuous e c) (two_bound e c) x

theorem prepare_covariant (t : ℝ) : Physical.Covariant (column e c t) (prepare e c t) :=
  (Physical.covariant_iff _ (column_det e c t) _).mpr
    (Product.implement_implements _ _ (allowed e c t))

theorem prepare_descends (t : ℝ) (x : Space) : prepare e c t x ∈ fixed e ↔ x ∈ fixed e :=
  descends e _ (column_det e c t) _ (prepare_covariant e c t) x

def onFixed (t : ℝ) := restrict e (prepare e c t) (prepare_descends e c t)

theorem onFixed_continuous (x : fixed e) : Continuous (fun t => onFixed e c t x) :=
  (prepare_continuous e c x.val).subtype_mk (fun t => (prepare_descends e c t _).mpr x.property)

def state (t : ℝ) : fixed e := onFixed e c t (ground e)

theorem state_val (t : ℝ) : (state e c t).val = prepare e c t Physical.vacuumKet := rfl

theorem unit (t : ℝ) : ‖state e c t‖ = 1 := by
  rw [state,LinearIsometryEquiv.norm_map,ground_norm]

theorem state_continuous : Continuous (state e c) := onFixed_continuous e c _

#print axioms column_eq
#print axioms allowed
#print axioms two_bound
#print axioms prepare_covariant
#print axioms onFixed_continuous
#print axioms unit
#print axioms state_continuous

end ADM.Quantum.HJ.Flow.DeSitter.Torus
