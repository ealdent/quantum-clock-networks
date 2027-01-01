import JetWardLimitWords

/-! # Homogeneous operator words on the varying invariant domains -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1400000

abbrev OpNet (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)] :=
  (n : ℕ) → Module.End ℝ (E n)

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable (A : Scheme E)

def normal (f : R) : OpNet E := fun n => (A n).H f

def raw : List R → OpNet E
  | [] => 1
  | f :: xs => normal A f * raw xs

def state (P : OpNet E) : ∀ n, E n := fun n => P n (A n).seed

theorem raw_append (xs ys : List R) : raw A (xs ++ ys) = raw A xs * raw A ys := by
  induction xs with
  | nil => simp only [List.nil_append,raw,one_mul]
  | cons f xs ih => rw [List.cons_append,raw,raw,ih,mul_assoc]

theorem raw_word (xs ys : List R) (n : ℕ) :
    raw A xs n ((A n).word ys) = (A n).word (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    change (A n).H f (raw A xs n ((A n).word ys)) = (A n).H f ((A n).word (xs++ys))
    rw [ih]

theorem raw_seed (xs : List R) (n : ℕ) : state A (raw A xs) n = (A n).word xs := by
  simpa only [List.append_nil] using raw_word A xs [] n

theorem raw_adj (xs : List R) (n : ℕ) (v w : E n) :
    ⟪v,raw A xs n w⟫_ℝ = ⟪raw A xs.reverse n v,w⟫_ℝ := by
  induction xs generalizing v with
  | nil => rfl
  | cons f xs ih =>
    rw [List.reverse_cons,raw_append]
    change ⟪v,(A n).H f (raw A xs n w)⟫_ℝ =
      ⟪raw A xs.reverse n ((A n).H f v),w⟫_ℝ
    rw [← Stage.symm,ih]

inductive Degree : ℕ → OpNet E → Prop
  | word (xs : List R) : Degree xs.length (raw A xs)
  | sub {k : ℕ} {P Q} : Degree k P → Degree k Q → Degree k (P-Q)

/-- At depth d only matrix tests with exactly d outside letters are used.
The first b letters on the bra can be kept in reserve throughout. -/
def Silent (d b : ℕ) (P : OpNet E) : Prop :=
  ∀ xs ys : List R, xs.length + ys.length = d → b ≤ xs.length →
    Tendsto (fun n => ⟪(A n).word xs,P n ((A n).word ys)⟫_ℝ) atTop (𝓝 0)

variable {A} {k l d b : ℕ} {P Q W : OpNet E}

theorem deg_normal (A : Scheme E) (u : R) : Degree A 1 (normal A u) := by
  simpa only [raw,mul_one,List.length_cons,List.length_nil] using Degree.word (A:=A) [u]

theorem Degree.mul (hp : Degree A k P) (hq : Degree A l Q) : Degree A (k+l) (P*Q) := by
  induction hp with
  | word xs =>
    induction hq with
    | word ys => rw [← raw_append,← List.length_append]; exact .word _
    | sub _ _ ih ik => rw [mul_sub]; exact ih.sub ik
  | sub _ _ ih ik => rw [sub_mul]; exact ih.sub ik

theorem Degree.cap (hp : Degree A k P) (hw : WordCap A k) : Capped (state A P) := by
  induction hp with
  | word xs =>
    simpa only [show state A (raw A xs) = fun n => (A n).word xs from funext (raw_seed A xs)]
      using hw xs rfl
  | sub _ _ ih ik => exact (ih hw).sub (ik hw)

theorem Silent.sub (hp : Silent A d b P) (hq : Silent A d b Q) : Silent A d b (P-Q) := by
  intro v w h h₀
  simpa only [Pi.sub_apply,LinearMap.sub_apply,inner_sub_right,sub_zero] using
    (hp v w h h₀).sub (hq v w h h₀)

theorem Silent.add (hp : Silent A d b P) (hq : Silent A d b Q) : Silent A d b (P+Q) := by
  intro v w h h₀
  simpa only [Pi.add_apply,LinearMap.add_apply,inner_add_right,add_zero] using
    (hp v w h h₀).add (hq v w h h₀)

theorem Silent.left (hs : Silent A d b W) (hp : Degree A k P) (h : l+k=d) :
    Silent A l b (P*W) := by
  induction hp with
  | word xs =>
    intro v w e h₀
    have hn := hs (xs.reverse++v) w (by rw [List.length_append,List.length_reverse]; omega)
      (by rw [List.length_append]; omega)
    simpa only [Pi.mul_apply,Module.End.mul_apply,raw_adj,raw_word] using hn
  | sub _ _ ih ik => rw [sub_mul]; exact (ih h).sub (ik h)

theorem Silent.right (hs : Silent A d b W) (hp : Degree A k P) (h : l+k=d) :
    Silent A l b (W*P) := by
  induction hp with
  | word xs =>
    intro v w e h₀
    have hn := hs v (xs++w) (by rw [List.length_append]; omega) h₀
    simpa only [Pi.mul_apply,Module.End.mul_apply,raw_word] using hn
  | sub _ _ ih ik => rw [mul_sub]; exact (ih h).sub (ik h)

theorem Silent.test (hs : Silent A k k P) (hq : Degree A k Q) :
    Tendsto (fun n => ⟪state A Q n,state A P n⟫_ℝ) atTop (𝓝 0) := by
  induction hq with
  | word xs =>
    simp_rw [raw_seed]
    exact hs xs [] rfl le_rfl
  | sub _ _ ih ik =>
    simpa only [state,Pi.sub_apply,LinearMap.sub_apply,inner_sub_left,sub_zero] using
      (ih hs).sub (ik hs)

theorem Silent.fades (hs : Silent A k k P) (hp : Degree A k P) : Fades (state A P) :=
  Fades.of_sq (hs.test hp)

#print axioms Degree.cap
#print axioms Silent.left
#print axioms Silent.fades
end ADM.Quantum.JetWard.Regulated
