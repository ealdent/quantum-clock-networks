import GowdyPreparation
import QuantumInterference
import GowdyIdentification

/-! # A common, bounded measurement of the two geometric endpoints

Compress the binary interference experiment to the translation-fixed
space. The ambient displacement alone need not preserve this space.
The measurement operator and the three preparations are defined
independently of the two unknown areas.
-/
noncomputable section
namespace ADM.Gowdy.Endpoints
open Weyl Product Physical UV Binary
open scoped InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 210000

def eye : Label := ⟨0,1,0,0⟩
def look (i : ℕ) : fixed →ₗ[ℂ] fixed := test fixed.subtypeₗᵢ (Local i eye)

theorem look_effect (i : ℕ) : Effect (look i) :=
  test_effect fixed.subtypeₗᵢ (Local i eye)

theorem local_coefficient (i : ℕ) (q p : ℝ) :
    ⟪vacuumKet,Local i ⟨q,p,0,0⟩ vacuumKet⟫_ℂ = (Real.exp (-(q^2+p^2)/4):ℂ) := by
  rw [local_vacuum,slot_apply,vacuumKet,inner_fill_right]
  have he : fill (reference Position₂.h) i Position₂.h.val = reference Position₂.h :=
    fill_self _ _
  rw [he,inner_self_eq_norm_sq_to_K,reference_norm]
  change (1:ℂ)^2 * ⟪vacuum₂,coherent ⟨q,p,0,0⟩⟫_ℂ = _
  rw [coherent,vacuum₂,inner_ket₂,vacuum_coefficient,vacuum_coefficient]
  simp

def target (M : Step) (l : ℝ) : Label := ⟨-M.b,M.a+l*M.b,0,0⟩

theorem transfer_target (M : Step) (hm : M.det = 1) (l : ℝ) :
    Label.transfer M (Label.transfer (shear l) (target M l)) = eye := by
  unfold Step.det at hm
  simp only [Label.transfer,Step.top,Step.bot,target,shear,eye,Label.mk.injEq]
  refine ⟨by ring,?_,by ring,by ring⟩
  linear_combination hm

theorem conjugate (s t : Time) (i : ℕ) (l : ℝ) (x : Sector) :
    evolution s t (kick i l (Local i (target (Fock.transfer s t i) l) x)) =
      Local i eye (evolution s t (kick i l x)) := by
  rw [kick_local,covariant,transfer_target _ (Fock.determinant s t i)]

def reading (s t : Time) (i : ℕ) (l : ℝ) := prob (look i) (Physical.evolve s t (prepare i l))

theorem reading_eq (s t : Time) (i : ℕ) (l : ℝ) :
    reading s t i l = response (scaled (freq i) s t) l := by
  have hx : ‖Physical.evolve s t (prepare i l)‖ = 1 :=
    ((Physical.evolve s t).norm_map _).trans (prepare_unit i l)
  rw [reading,look,test_rule _ _ hx]
  change (1+(⟪evolution s t (kick i l vacuumKet),
    Local i eye (evolution s t (kick i l vacuumKet))⟫_ℂ).re)/2 = _
  rw [← conjugate,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,
    target,local_coefficient,Complex.ofReal_re,neg_sq]
  rfl

theorem recover (s t r u : Time) :
    (∀ i, ∀ l ∈ ({-1,0,1} : Finset ℝ), reading s t i l = reading r u i l) ↔
      (s = r ∧ t = u) ∨ (s = t ∧ r = u) := by
  simp only [reading_eq]
  exact (identify s.property t.property r.property u.property).trans (by simp [Subtype.val_inj])

theorem passive (s t u : Time) (h : ∀ i, prob (look i) (state s t) = prob (look i) (state s u)) :
    t = u := by
  apply Subtype.ext
  apply Signal.injective s.property _ _ t.property u.property
  intro n
  have he : reading s t n 0 = reading s u n 0 := by
    rw [reading,reading,prepare_zero]
    exact h n
  rw [reading_eq,reading_eq] at he
  simpa only [power,zero_mul,add_zero,zero_add,Step.position,add_comm] using power_eq he

#print axioms look_effect
#print axioms local_coefficient
#print axioms transfer_target
#print axioms conjugate
#print axioms reading_eq
#print axioms recover
#print axioms passive
end ADM.Gowdy.Endpoints
