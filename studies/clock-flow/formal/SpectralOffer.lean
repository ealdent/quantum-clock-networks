import ClockFlow.Simultaneous

/-! Finite spectral coordinates for the tuned clock. A single
matrix and starting vector serve all the specified distances. -/
noncomputable section
namespace ClockFlow.Quadrature
open Real Distance Finset Sustained
variable {q : ℝ} {m i j : ℕ}

variable {s : Finset ℕ} {C : ℝ}

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Option (Fin (m+1)))
def point (q : ℝ) (m : ℕ) (j : Option (Fin (m+1))) := j.elim (pole q) (fun r => node (m+1) r)
def amp (q C : ℝ) (m : ℕ) (s : Finset ℕ) (j : Fin (m+1)) :=
  √(C*density q m (node (m+1) j)*weight q s (node (m+1) j)/(m+1))
def packet (q C : ℝ) (m : ℕ) (s : Finset ℕ) : (ℝ → ℝ) →ₗ[ℝ] Space m where
  toFun p := WithLp.toLp 2 (fun j => j.elim 1 (amp q C m s) * p (point q m j))
  map_add' p r := by ext; simp [mul_add]
  map_smul' a p := by ext; simp [mul_left_comm]

def clock (q : ℝ) (m : ℕ) : Module.End ℝ (Space m) where
  toFun x := WithLp.toLp 2 (fun i => point q m i * x i)
  map_add' x y := by ext; simp [mul_add]
  map_smul' r x := by ext; simp [mul_left_comm]

def ground (m : ℕ) : Space m := WithLp.toLp 2 fun i => i.elim 1 (fun _ => 0)
def near (q C : ℝ) (m : ℕ) (s : Finset ℕ) (n : ℕ) :=
  Submodule.map (packet q C m s) (poly n)

theorem hermitian (q : ℝ) (m : ℕ) : (clock q m).IsSymmetric := by
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  apply sum_congr rfl
  intro j _
  simp [clock]
  ring

theorem stationary (q : ℝ) (m : ℕ) : clock q m (ground m) = pole q • ground m := by
  ext j
  cases j <;> simp [clock,ground,point]

theorem angular_expansion (p : ℝ → ℝ) (a : i ≤ j)
    (u : p ∈ poly i) : p ∈ poly j := by
  apply Submodule.span_mono (s := {f | ∃ k ≤ i, wave k = f}) _ u
  rintro _ ⟨k,b,rfl⟩
  exact ⟨k,b.trans a,rfl⟩

theorem advance (p : ℝ → ℝ) (u : p ∈ poly i) : (fun x => x*p x) ∈ poly (i+1) := by
  rw [poly] at u
  induction u using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k,b,rfl⟩ := h
    cases k with
    | zero =>
      have e : (fun x => x*wave 0 x) = wave 1 := by ext; simp [wave]
      rw [e]
      exact Submodule.subset_span ⟨1,by omega,rfl⟩
    | succ k =>
      have e : (fun x => x*wave (k+1) x) = (1/2:ℝ) • (wave (k+2)+wave k) := by
        ext
        rw [Pi.smul_apply,Pi.add_apply,wave,smul_eq_mul]
        ring
      rw [e]
      exact (poly _).smul_mem _ ((poly _).add_mem (Submodule.subset_span ⟨k+2,by omega,rfl⟩)
        (Submodule.subset_span ⟨k,by omega,rfl⟩))
  | zero => simp; exact (poly _).zero_mem
  | add x y _ _ a b =>
    simp only [Pi.add_apply,mul_add]
    exact (poly _).add_mem a b
  | smul c x _ a =>
    simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm] using (poly (i+1)).smul_mem c a

theorem localize (q C : ℝ) (m : ℕ) (s : Finset ℕ) (h : i ≤ j) :
    (clock q m ^ i) (packet q C m s 1) ∈ near q C m s j := by
  suffices (clock q m ^ i) (packet q C m s 1) ∈ near q C m s i by
    obtain ⟨p,a,b⟩ := this
    exact ⟨p,angular_expansion _ h a,b⟩
  clear h
  induction i with
  | zero =>
    exact ⟨1,Submodule.subset_span ⟨0,le_rfl,by ext; simp [wave]⟩,by rw [pow_zero]; rfl⟩
  | succ i ih =>
    obtain ⟨p,u,e⟩ := ih
    refine ⟨_,advance p u,?_⟩
    rw [pow_succ',Module.End.mul_apply,← e]
    ext
    simp [packet,clock,mul_left_comm]

end ClockFlow.Quadrature
