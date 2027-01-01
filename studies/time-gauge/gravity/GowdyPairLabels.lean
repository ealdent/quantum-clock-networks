import GowdyPairOperator

/-! # The real rotation on the cosine and sine mode labels

Both position and momentum transform by the same oriented rotation.
The symplectic form and the Euclidean distance are invariant.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open Real UV

namespace Label

def rot (θ : ℝ) (z : Label) : Label :=
  ⟨cos θ * z.q + sin θ * z.r, cos θ * z.p + sin θ * z.s,
    -sin θ * z.q + cos θ * z.r, -sin θ * z.p + cos θ * z.s⟩

def transfer (M : Step) (z : Label) : Label :=
  ⟨M.top z.q z.p,M.bot z.q z.p,M.top z.r z.s,M.bot z.r z.s⟩

def plus (z w : Label) : Label := ⟨z.q+w.q,z.p+w.p,z.r+w.r,z.s+w.s⟩

def symp (z w : Label) : ℝ := z.p*w.q-z.q*w.p + (z.s*w.r-z.r*w.s)

def distanceSq (z w : Label) : ℝ :=
  (w.q-z.q)^2 + (w.p-z.p)^2 + ((w.r-z.r)^2 + (w.s-z.s)^2)

theorem rot_zero (z : Label) : rot 0 z = z := by simp [rot]

theorem rot_add (θ φ : ℝ) (z : Label) :
    rot (θ+φ) z = rot θ (rot φ z) := by
  simp only [rot,cos_add,sin_add]
  congr 1 <;> ring

theorem rot_surjective (θ : ℝ) : Function.Surjective (rot θ) := by
  intro z
  exact ⟨rot (-θ) z,by rw [← rot_add,add_neg_cancel,rot_zero]⟩

theorem rot_plus (θ : ℝ) (z w : Label) :
    rot θ (plus z w) = plus (rot θ z) (rot θ w) := by
  simp only [rot,plus]
  congr 1 <;> ring

theorem rot_transfer (θ : ℝ) (M : Step) (z : Label) :
    rot θ (transfer M z) = transfer M (rot θ z) := by
  simp only [rot,transfer,Step.top,Step.bot]
  congr 1 <;> ring

theorem rot_symp (θ : ℝ) (z w : Label) : symp (rot θ z) (rot θ w) = symp z w := by
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) * symp z w := by simp only [symp,rot]; ring
    _ = _ := by rw [sin_sq_add_cos_sq,one_mul]

theorem rot_distance (θ : ℝ) (z w : Label) :
    distanceSq (rot θ z) (rot θ w) = distanceSq z w := by
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) * distanceSq z w := by simp only [distanceSq,rot]; ring
    _ = _ := by rw [sin_sq_add_cos_sq,one_mul]

end Label

def W₂ (z : Label) := pair (W z.q z.p) (W z.r z.s)

theorem W₂_vacuum (z : Label) : W₂ z vacuum₂ = coherent z := by
  rw [W₂,vacuum₂,pair_ket₂,coherent]

theorem coherent_gram (z w : Label) :
    ⟪coherent z,coherent w⟫_ℂ =
      phase (-Label.symp z w/2) * (Real.exp (-Label.distanceSq z w/4):ℂ) := by
  rw [coherent,coherent,inner_ket₂,W_gram,W_gram,vacuum_coefficient,vacuum_coefficient,
    mul_mul_mul_comm,← phase_add,← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  · unfold Label.symp; ring
  · congr 1; unfold Label.distanceSq; ring

theorem W₂_coherent (z w : Label) :
    W₂ z (coherent w) = phase (Label.symp z w/2) • coherent (Label.plus z w) := by
  rw [W₂,coherent,pair_ket₂,W_mul,W_mul,ket₂_smul_left,ket₂_smul_right,smul_smul,
    ← phase_add,show (z.p*w.q-z.q*w.p)/2+(z.s*w.r-z.r*w.s)/2 =
      Label.symp z w/2 by unfold Label.symp; ring]
  rfl

#print axioms Label.rot_symp
#print axioms Label.rot_distance
#print axioms coherent_gram
#print axioms W₂_coherent
end ADM.Gowdy.Weyl
