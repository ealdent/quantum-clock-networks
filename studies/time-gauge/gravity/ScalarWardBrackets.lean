import ScalarWardPlane

/-! # The locality tests at arbitrary depth on actual commutator words -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Commutator
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable {A : Scheme E}

local notation "br" => JetWard.Regulated.comm
variable {d : ℕ}

/-- Outside d normal insertions on each side, disjoint shift candidates
commute weakly. No operator product on a limiting Hilbert space appears. -/
def BetweenAt (A : Scheme E) (d : ℕ) : Prop :=
  ∀ f g h k : R, Apart f h → Apart f k → Apart g h → Apart g k →
    Within A d d (br (brackets A f g) (brackets A h k))

theorem betweenAt (h₀ : WeakAt A (d+2) d) (h₁ : WeakAt A (d+1) (d+1)) : BetweenAt A d := by
  intro f g h k ef eh eg ek
  have row (u : R) (hf : Apart u h) (hg : Apart u k) (i j : ℕ)
      (hi : WeakAt A (i+1) j) (hj : WeakAt A i (j+1)) :
      Within A i j (br (normal A u) (brackets A h k)) := by
    have e : br (normal A u) (brackets A h k) =
        br (normal A h) (brackets A u k) - br (normal A k) (brackets A u h) := by
      simp only [brackets,JetWard.Regulated.comm,sub_mul,mul_sub,mul_assoc]
      abel
    rw [e]
    exact ((within_of_disjoint hi hg).wrap (within_of_disjoint hj hg) h).sub
      ((within_of_disjoint hi hf).wrap (within_of_disjoint hj hf) k)
  rw [brackets,JetWard.Regulated.jacobi]
  exact ((row g eg ek (d+1) d h₀ h₁).wrap (row g eg ek d (d+1) h₁ (within_flip h₀)) f).sub
    ((row f ef eh (d+1) d h₀ h₁).wrap (row f ef eh d (d+1) h₁ (within_flip h₀)) g)

theorem pair_trade (A : Scheme E) (n : ℕ) (f g : Fin (d+2) → R) :
    out A d n (Depth.barter (first d) (next d) f g) =
      (A n).bracket (g (first d)) (g (next d)) ((A n).word (rest f)) := by
  have he : rest (Depth.barter (first d) (next d) f g) = rest f := by
    apply congrArg List.ofFn
    funext j
    have hj : j.succ.succ ≠ next d := fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
    rw [Depth.barter,Function.update_of_ne hj,Function.update_of_ne (Fin.succ_ne_zero _)]
  rw [out_apply,he,Depth.barter,Function.update_of_ne (distinct d),
    Function.update_self,Function.update_self]

theorem BetweenAt.trade (hw : BetweenAt A d) :
    Depth.Trade (first d) (next d) (out A d) := by
  intro f g ef eh eg ek
  have he := (hw _ _ _ _ ef eh eg ek (rest f) (rest g) (rest_length f) (rest_length g)).neg
  rw [neg_zero] at he
  apply he.congr'
  filter_upwards with n
  let B (z : Fin (d+2) → R) := (A n).bracket (z (first d)) (z (next d))
  let V (z : Fin (d+2) → R) := (A n).word (rest z)
  rw [pair_trade,pair_trade,out_apply,out_apply]
  change -⟪V f,B f (B g (V g)) - B g (B f (V g))⟫_ℝ =
    ⟪B f (V f),B g (V g)⟫_ℝ - ⟪B g (V f),B f (V g)⟫_ℝ
  have hs (z : Fin (d+2) → R) (x y : E n) : ⟪x,B z y⟫_ℝ = -⟪B z x,y⟫_ℝ := by
    rw [real_inner_comm y (B z x)]
    exact Stage.skew _ _ _ _ _
  rw [inner_sub_right,hs f (V f),hs g (V f)]
  ring

#print axioms betweenAt
#print axioms BetweenAt.trade
end ADM.Quantum.ScalarWard.Commutator
