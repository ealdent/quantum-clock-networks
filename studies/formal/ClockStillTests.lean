import Formal.ClockStillAudit
import Formal.ClockStillRead

/-! Two different lost coherences. A tag of D ∧ K removes the
interference in the tick branch, but preserves the signed-Q test.
A classical record of Q does the reverse. -/
noncomputable section
namespace ClockNetwork.StillTests
open StillGround StillModel StillModel.Site StillRead StillAudit

/-- Histories in which this label disagrees must add incoherently
if an orthogonal label is ignored. -/
def mark (x : Bits) := x D && x K

def tag (ρ : Kernel Site) : Kernel Site :=
  fun x y => if mark x = mark y then ρ x y else 0

theorem tag_fourier (x y : Bits) (ρ : Kernel Site) :
    (∑ h : Bool, chi (mark x) h * chi (mark y) h * ρ x y)/2 = tag ρ x y := by
  rw [← Finset.sum_mul, orthogonal, tag]
  split <;> ring

/-- The readout test only needs X at Q and Z labels at D,K,W. -/
theorem test_rule (x : Bits) : phase polynomial Q x = sign (x D && x K && x W) := by
  rw [phase, ← sign_xor, difference Q x rfl]
  rfl

theorem invisible (ρ : Kernel Site) :
    pass polynomial Q (tag ρ) = pass polynomial Q ρ := by
  have e (x : Bits) : mark (StillGround.flip Q x) = mark x := rfl
  simp only [pass, traceRe, tag, e, if_true]

theorem signatures (f : Ket Site) (hf : H polynomial enabled f = 0) (hn : mass f = 1) :
    pass polynomial Q (density f) = 1 ∧
    pass polynomial Q (tag (density f)) = 1 ∧
    pass polynomial Q (dephase Q (density f)) = 1/2 ∧
    pass polynomial Q (dephase Q (tag (density f))) = 1/2 := by
  have h := ground_pass polynomial enabled Q f stable (fun _ => rfl) hf hn
  rw [invisible, h, discard_pass polynomial Q f hn, dephase_pass]
  have t : traceRe (tag (density f)) = 1 := by
    simpa [traceRe, tag] using (trace_density f).trans hn
  rw [t]
  norm_num

/-- Dephasing Q is invisible in *every* block-diagonal effect,
including all recorded questions and the detector table. -/
def evaluate (ρ F : Kernel Site) := ∑ x, ∑ y, ρ x y * F y x

theorem same_table (ρ F : Kernel Site) (off : ∀ x y, x Q ≠ y Q → F x y = 0) :
    evaluate (dephase Q ρ) F = evaluate ρ F := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases e : x Q = y Q
  · simp [dephase, e]
  · rw [off y x (Ne.symm e), mul_zero, mul_zero]

/-- On a fixed Q,K block, ignoring the hidden mark along with W
has exactly the overlap of the keep branch, for either q. -/
theorem marked_overlap (d e q k : Bool) :
    (if witness d q k = witness e q k ∧ (d && k) = (e && k) then (1:ℝ) else 0) =
      if d = e then 1 else LocalPorts.coherent false k := by
  cases d <;> cases e <;> cases q <;> cases k <;> rfl

theorem marked_prediction (p r s : ℝ) :
    LocalScore.withTag p 0 r s = OrderEcho.probability (1/2) r s ∧
    LocalScore.wins 0 = 1/2 := by
  rw [LocalScore.irreversible, LocalScore.table]
  norm_num [LocalScore.internal_test]

/-- In the released model a selected arm is a zero vector of the
Hamiltonian. The same nonzero vector fails the original ground constraint. -/
theorem selected (f : Ket Site) (b : Bool) (hf : H polynomial enabled f = 0) (hn : mass f = 1) :
    H polynomial StillChoice.released (post Q b f) = 0 ∧
    energy polynomial enabled (post Q b f) = 1/4 := by
  obtain ⟨c,h⟩ := (kernel_iff polynomial enabled f stable connected).mp hf
  refine ⟨(StillChoice.free _).mpr ⟨fun q => if q = b then c else 0, ?_⟩,
    branch_energy polynomial enabled Q f b stable (fun _ => rfl) hf hn⟩
  funext x
  simp [post, StillChoice.code, h, ite_mul]

/-! A separate memory cannot learn the prediction while the original
device remains in its one-dimensional allowed space. This is a joint
state statement. It requires no account of the measurement process. -/
section Memory
open ComplexConjugate
variable {I M : Type} [Fintype I] [DecidableEq I]
    (φ : Cube I → Bool) (guard : I → Cube I → Bool)
    (ρ : Cube I × M → Cube I × M → ℂ)
    (hs : Stable guard) (hc : Connected guard)
    (herm : ∀ u v, ρ u v = conj (ρ v u))
    (supported : ∀ m v, H φ guard (fun x => ρ (x,m) v) = 0)

include hs hc herm supported

/-- Every matrix block is a multiple of the same rank-one matrix.
The factor for the memory absorbs the normalization constant. -/
theorem factor :
    ∃ τ : M → M → ℂ, ∀ x y m n,
      ρ (x,m) (y,n) = τ m n * (sign (φ x) * sign (φ y)) := by
  let o : Cube I := fun _ => false
  have col (x : Cube I) (m : M) (v : Cube I × M) :
      ρ (x,m) v = ρ (o,m) v * sign (φ o) * sign (φ x) := by
    obtain ⟨a,ha⟩ := (kernel_iff φ guard _ hs hc).mp (supported m v)
    change ∀ z, ρ (z,m) v = a * sign (φ z) at ha
    rw [ha x, ha o, mul_assoc a, sign_sq, mul_one]
  refine ⟨fun m n => ρ (o,m) (o,n), ?_⟩
  intro x y m n
  rw [col x, herm (o,m) (y,n), col y, map_mul, map_mul, sign_real, sign_real,
    ← herm (o,m) (o,n)]
  calc
    _ = ρ (o,m) (o,n) * (sign (φ x) * sign (φ y)) * (sign (φ o) * sign (φ o)) := by ring
    _ = _ := by rw [sign_sq, mul_one]

/-- The two unnormalized memory matrices for a Z read coincide entry
by entry. Hence no measurement of that memory predicts this bit. -/
theorem no_copy (i : I) (m n : M) :
    (∑ x : Cube I, if x i then ρ (x,m) (x,n) else 0) =
    ∑ x : Cube I, if x i then 0 else ρ (x,m) (x,n) := by
  obtain ⟨τ,h⟩ := factor φ guard ρ hs hc herm supported
  let e : Cube I ≃ Cube I :=
    ⟨StillGround.flip i, StillGround.flip i, flip_flip i, flip_flip i⟩
  rw [← Equiv.sum_comp e (fun x => if x i then ρ (x,m) (x,n) else 0)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [h, sign_sq, mul_one]
  have he : (e x) i = !x i := by simp [e, StillGround.flip]
  rw [he]
  cases x i <;> rfl

end Memory
end ClockNetwork.StillTests
