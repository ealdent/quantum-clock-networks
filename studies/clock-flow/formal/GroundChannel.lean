import ClockFlow.GroundChoice

/-! The recovered channel is independent of the maximizing ket.
Labeled branches additionally require a specified output readout. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexConjugate
variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L]

def fibre (Y : Matrix (L × I) I ℂ) (l : L) : Obs I :=
  Matrix.of fun a b => Y (l,a) b

def decode [DecidableEq L] (G : Obs (L × I)) (v : L → ℂ) (M : Obs I) : Obs I :=
  let B := fibre (partner G (port I v))
  ∑ l, B l * M * (B l)ᴴ

omit [Fintype I] [Fintype L] in
theorem anchor_phase (c : ℂ) :
    port I (c • anchor L) = c • blank I L := by
  ext x i : 1
  rcases x with ⟨_|l,a⟩ <;> simp [port,empty_row,idle_row,at_blank,off_blank,mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem phase_unit {v : Option L → ℂ} (u : bracket v v = 1)
    (b : v=v none • anchor L) : v none * conj (v none)=1 := by
  have r (l : L) : v (some l) = 0 := by
    simpa [off_blank] using congrFun b (some l)
  simpa [bracket,Fintype.sum_option,r,mul_comm] using u

variable {K : L → Obs I} [Nonempty I] [DecidableEq L]
theorem decode_rows (h : Complete K) (t : ∀ l, trace (K l) = 0)
    (a : Multiple K) {v : Option L → ℂ} (m : Maximum (code K) v) :
    partner (code K) (port I v) = v none • output K := by
  have b := wins_only h t a m
  calc
    _ = partner (code K) (port I (v none • anchor L)) := congrArg _ (congrArg (port I) b)
    _ = v none • output K := by
      rw [anchor_phase,partner,Matrix.mul_smul,← partner,code,recover (images h)]

theorem decode_all (h : Complete K) (t : ∀ l, trace (K l) = 0)
    (a : Multiple K) {v : Option L → ℂ} (m : Maximum (code K) v) (M : Obs I) :
    decode (code K) v M = ∑ l, K l * M * (K l)ᴴ := by
  have z := phase_unit m.1 (wins_only h t a m)
  have f (l : L) : fibre (v none • output K) (some l) = v none • K l := rfl
  have d : fibre (v none • output K) none = 0 := by
    ext i j : 1
    simp [fibre,no_return]
  unfold decode
  rw [decode_rows h t a m]
  dsimp only
  rw [Fintype.sum_option,d,Matrix.zero_mul,Matrix.zero_mul,zero_add]
  apply sum_congr rfl
  intro l _
  rw [f,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← starRingEnd_apply,z,one_smul]

end ClockFlow.GroundRelation
