import ScalarWardCarrier

/-!
# The two-commutator locality test

Only two selected splits of the ordinary disjoint HH tests are used to
derive this identity. No norm estimate on any raw four-letter word enters.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Commutator
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable {A : Scheme E}

local notation "br" => JetWard.Regulated.comm

def brackets (A : Scheme E) (f g : R) := br (normal A f) (normal A g)

def Within (A : Scheme E) (k l : ℕ) (P : OpNet E) : Prop :=
  ∀ v w : List R, v.length=k → w.length=l →
    Tendsto (fun n => ⟪(A n).word v,P n ((A n).word w)⟫_ℝ) atTop (𝓝 0)

def Between (A : Scheme E) : Prop :=
  ∀ f g h k : R, Apart f h → Apart f k → Apart g h → Apart g k →
    Within A 2 2 (br (brackets A f g) (brackets A h k))

variable {k l : ℕ} {P Q : OpNet E}

theorem Within.sub (hp : Within A k l P) (hq : Within A k l Q) :
    Within A k l (P-Q) := by
  intro v w hv hw
  simpa only [Pi.sub_apply,LinearMap.sub_apply,inner_sub_right,sub_zero] using
    (hp v w hv hw).sub (hq v w hv hw)

theorem Within.wrap (hp : Within A (k+1) l P) (hq : Within A k (l+1) P) (f : R) :
    Within A k l (br (normal A f) P) := by
  intro v w hv hw
  have hh := (hp (f::v) w (by simp [hv]) hw).sub (hq v (f::w) hv (by simp [hw]))
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards with n
  change ⟪(A n).H f ((A n).word v),P n ((A n).word w)⟫_ℝ - _ =
    ⟪(A n).word v,(A n).H f (P n ((A n).word w)) - P n ((A n).H f ((A n).word w))⟫_ℝ
  rw [(A n).symm,inner_sub_right]
  rfl

theorem within_of_disjoint (h : WeakAt A k l) {f g : R} (e : Apart f g) :
    Within A k l (brackets A f g) := h f g e.disjoint

theorem within_flip (h : WeakAt A k l) : WeakAt A l k := by
  intro f g he v w hv hw
  have hh := (h _ _ he w v hw hv).neg
  rw [neg_zero] at hh
  apply hh.congr'
  filter_upwards with n
  rw [Stage.skew _ _ _ ((A n).word v),real_inner_comm]

theorem between (h₀ : WeakAt A 4 2) (h₁ : WeakAt A 3 3) : Between A := by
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
  exact ((row g eg ek 3 2 h₀ h₁).wrap (row g eg ek 2 3 h₁ (within_flip h₀)) f).sub
    ((row f ef eh 3 2 h₀ h₁).wrap (row f ef eh 2 3 h₁ (within_flip h₀)) g)

theorem Between.swap (hw : Between A) {f g h k : R}
    (ef : Apart f h) (eh : Apart f k) (eg : Apart g h) (ek : Apart g k) (a b c d : R) :
    Tendsto (fun n =>
      ⟪vector A n f g a b,vector A n h k c d⟫_ℝ -
      ⟪vector A n h k a b,vector A n f g c d⟫_ℝ) atTop (𝓝 0) := by
  have he := (hw _ _ _ _ ef eh eg ek [a,b] [c,d] rfl rfl).neg
  rw [neg_zero] at he
  apply he.congr'
  filter_upwards with n
  change -⟪(A n).word [a,b], (A n).bracket f g ((A n).bracket h k ((A n).word [c,d])) -
    (A n).bracket h k ((A n).bracket f g ((A n).word [c,d]))⟫_ℝ = _
  rw [inner_sub_right,Stage.skew,Stage.skew _ h k ((A n).word [a,b])]
  unfold vector
  rw [real_inner_comm ((A n).bracket h k ((A n).word [c,d])),
    real_inner_comm ((A n).bracket f g ((A n).word [c,d]))]
  ring

#print axioms between
#print axioms Between.swap
end ADM.Quantum.ScalarWard.Commutator
