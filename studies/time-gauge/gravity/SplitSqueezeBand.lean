import SplitSqueezeSharp
import SplitMomentFour

/-! # Recover bounded local blocks after the global linear cancellation -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}
abbrev Stage (j : ℕ) := Site (W.index j)
abbrev Piece (j : ℕ) := Chart (W.index j) Slot

/-- Degree two and higher on the unit-amplitude site frame. -/
def tail (j : ℕ) (d : ℝ) (K : ℕ) (P : Piece j) : Piece j :=
  Block.collect (Ico 2 (K+1)) fun k =>
    (FlatPair.degree (diagStep _) k P).scale ((d * Cloud.t j)^k)

theorem homogeneous (P : Piece j) (d : ℝ) (k : ℕ) (h : P.On (fun l => l.length = k)) :
    (P.scale ((d * Cloud.t j)^k)).wick (Cloud.S j Slot) =
      (d:ℂ)^k • P.wick (Fock (W.index j)) := by
  rw [Block.wick_scale]
  have hs : P.wick (Cloud.S j Slot) =
      (Cloud.t j:ℂ)⁻¹ ^ k • P.wick (Fock (W.index j)) := by
    simp only [Block.wick,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases he : P.c i = 0
    · simp [he]
    rw [Cloud.S_W,h i hi he,smul_comm]
  rw [hs,smul_smul,Complex.ofReal_pow,Complex.ofReal_mul,←mul_pow,mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Cloud.t_pos j).ne'),mul_one]

theorem tail_wick {K : ℕ} (P : Stage j → Piece j) (d : ℝ)
    (hl : ∀ x, (P x).Degree K)
    (h₀ : ∑ x, (P x).eval (diagStep _) = 0)
    (h₁ : ∀ v, ∑ x, (traced v (P x)).eval (diagStep _) = 0) :
    ∑ x, (tail j d K (P x)).wick (Cloud.S j Slot) =
      ∑ x, (P x).wick (Semi.displaced (Fock _) (diagStep _) d) := by
  have h : ∀ x, (P x).On (fun l => l.length ≤ K) := fun x i hi _ => hl x i hi
  rw [sum_displaced_tail _ _ _ h h₀ h₁]
  simp only [tail,Block.wick_collect,homogeneous _ _ _ (degree_length _ _ _)]
  rw [sum_comm]
  simp only [←Finset.smul_sum]

theorem tail_length (d : ℝ) {K : ℕ} (hK : K ≤ 10) (P : Piece j) :
    (tail j d K P).On (fun l => 2 ≤ l.length ∧ l.length ≤ 10) := by
  refine Block.on_collect _ fun k hk => Block.On.scale _ ?_
  exact (degree_length _ _ _).mono fun _ he => he.symm ▸
    ⟨(mem_Ico.mp hk).1,(Nat.lt_succ_iff.mp (mem_Ico.mp hk).2).trans hK⟩

theorem tail_local (d : ℝ) (K : ℕ) {x : Stage j} {P : Piece j} (h : P.On (localWords x)) :
    (tail j d K P).On (localWords x) :=
  Block.on_collect _ fun k _ => Block.On.scale _ (degree_local h _ k)

/-- Only global cancellation was used in `tail_wick`. -/
def block (j : ℕ) (d r : ℝ) (x : Stage j) : Piece j :=
  ((tail j d 10 (expand _ kinetic x)).scale (r^2)).plus
    (tail j d 8 (expand _ potential x))

theorem block_length (j : ℕ) (d r : ℝ) (x : Stage j) :
    (block j d r x).On (fun l => 2 ≤ l.length ∧ l.length ≤ 10) :=
  Block.On.plus (Block.On.scale _ (tail_length d le_rfl _)) (tail_length d (by decide : 8 ≤ 10) _)

theorem block_local (j : ℕ) (d r : ℝ) (x : Stage j) :
    (block j d r x).On (localWords x) :=
  Block.On.plus (Block.On.scale _ (tail_local d _ (kinetic_local _)))
    (tail_local d _ (potential_local _))

#print axioms homogeneous
#print axioms tail_wick
#print axioms tail_length
#print axioms tail_local
#print axioms block_length
#print axioms block_local

end ADM.Split.Squeeze.Band
