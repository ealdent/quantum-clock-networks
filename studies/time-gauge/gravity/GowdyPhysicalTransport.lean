import GowdyPhysicalFixed

/-! # Strong paired harmonic transport and commutation with rotations

Applying the same squeezed unitary to both real harmonics makes the
two-oscillator overlap the square of the one-oscillator overlap. No
phase choice is needed to commute with any angular rotation. -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Weyl Position₂ UV Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 210000

def two (s t : Time) (i : ℕ) : Op H₂ :=
  Weyl.pair (Fock.one s t i) (Fock.one s t i)

theorem two_overlap (s t : Time) (i : ℕ) :
    ⟪Position₂.h.val,two s t i Position₂.h.val⟫_ℂ =
      ((1/‖(Fock.transfer s t i).alpha‖ : ℝ) : ℂ) :=
  pair_U_overlap _ (Fock.determinant s t i)

theorem two_allowed (s t : Time) : Restricted Position₂.h (two s t) :=
  Restricted.of_overlap _ (two_overlap s t) (fun _ => one_div_nonneg.mpr (norm_nonneg _))
    ((pair_deficit_iff _ (Fock.determinant s t)).mpr (scaled_square s.property t.property))

theorem two_continuous (s : Time) (i : ℕ) (x : H₂) :
    Continuous (fun t => two s t i x) :=
  pair_U_continuous (freq_pos i) s.property x

theorem two_deficit (s t : Time) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ᶠ u in 𝓝 t, ∀ i, deficit Position₂.h (two s u) i ≤ d i := by
  obtain ⟨d,hd,hb⟩ := Fock.local_bound s t
  refine ⟨_,hd.mul_left (2:ℝ),?_⟩
  filter_upwards [hb] with u hu
  intro i
  rw [deficit,overlap,two_overlap,Complex.ofReal_re]
  have he : weight (Fock.transfer s u i)^2 = 1/‖(Fock.transfer s u i).alpha‖ :=
    Real.sq_sqrt (one_div_nonneg.mpr (norm_nonneg _))
  nlinarith only [hu i,he,sq_nonneg (1-weight (Fock.transfer s u i))]

def transport (s t : Time) : Op Sector := implement Position₂.h _ (two_allowed s t)

theorem transport_continuous (s : Time) (x : Sector) :
    Continuous (fun t => transport s t x) :=
  implement_continuous _ (two s) (two_allowed s) (two_continuous s) (two_deficit s) x

theorem transport_implements (s t : Time) :
    Product.Implements Position₂.h (two s t) (transport s t) :=
  implement_implements _ _ (two_allowed s t)

theorem two_commute (s t : Time) (i : ℕ) (δ : ℝ) (x : H₂) :
    R δ (two s t i x) = two s t i (R δ x) :=
  R_commute δ _ (Fock.determinant s t i) x

theorem cutoff_rotate (s t : Time) (θ : ℕ → ℝ) (n : ℕ) (x : Sector) :
    rotate θ (cutoff Position₂.h (two s t) n x) =
      cutoff Position₂.h (two s t) n (rotate θ x) := by
  let T := cutoff Position₂.h (two s t) n
  have he : T.trans (rotate θ) = (rotate θ).trans T := by
    apply ket_ext
    intro f
    simp only [T,LinearIsometryEquiv.trans_apply,cutoff_ket,rotate_ket]
    apply congrArg ket
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Finset.range n
    · simp only [Position₂.rotated,change_apply,if_pos hi,two_commute]
    · simp only [Position₂.rotated,change_apply,if_neg hi]
  exact DFunLike.congr_fun he x

theorem transport_rotate (s t : Time) (θ : ℕ → ℝ) (x : Sector) :
    rotate θ (transport s t x) = transport s t (rotate θ x) := by
  have ha := (rotate θ).continuous.continuousAt.tendsto.comp
    (implement_tendsto _ _ (two_allowed s t) x)
  exact tendsto_nhds_unique (ha.congr' (Eventually.of_forall fun n =>
    cutoff_rotate s t θ n x)) (implement_tendsto _ _ (two_allowed s t) (rotate θ x))

theorem transport_shift (s t : Time) (δ : ℝ) (x : Sector) :
    shift δ (transport s t x) = transport s t (shift δ x) :=
  transport_rotate s t (angles δ) x

#print axioms two_allowed
#print axioms transport_continuous
#print axioms transport_rotate
#print axioms transport_shift
end ADM.Gowdy.Physical
