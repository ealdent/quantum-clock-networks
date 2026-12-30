import ModularTime.Physical

/-! Diagonalize a stationary matrix one energy block at a time. No
nondegeneracy or diagonal-within-block condition in the final theorem. -/
namespace ModularTime.Physical.Basis
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo SignalRead MeasureTheory Real DateBit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ} {C : Clock d} {L : ℝ}

abbrev space (C : Clock d) (e : ℝ) := {i // C.energy i = e}
def slice (C : Clock d) (e : ℝ) (M : CMat (Fin d)) : CMat (space C e) :=
  M.submatrix Subtype.val Subtype.val

variable (C) {M : CMat (Fin d)} (h : M.PosSemidef)
include h in
theorem positive (e : ℝ) : (slice C e M).PosSemidef := h.submatrix _

def localFrame (e : ℝ) : Frame (space C e) :=
  (positive C h e).isHermitian.eigenvectorUnitary
def localMass (e : ℝ) : space C e → ℝ := (positive C h e).isHermitian.eigenvalues

def vectors : CMat (Fin d) := Matrix.of fun i j =>
  if a : C.energy i = C.energy j then
    (localFrame C h (C.energy j)).val ⟨i,a⟩ ⟨j,rfl⟩ else 0
def mass (i : Fin d) := localMass C h (C.energy i) ⟨i,rfl⟩

theorem off {i j} (n : C.energy i ≠ C.energy j) : vectors C h i j = 0 := by
  simp [vectors,n]

theorem within {i j e} (u : C.energy i = e) (v : C.energy j = e) :
    vectors C h i j = (localFrame C h e).val ⟨i,u⟩ ⟨j,v⟩ := by
  cases v
  simp only [vectors,of_apply,dif_pos u]

theorem particle {i e} (u : C.energy i = e) :
    mass C h i = localMass C h e ⟨i,u⟩ := by subst e; rfl

theorem restrict {e : ℝ} (f : Fin d → ℂ) (z : ∀ i, C.energy i ≠ e → f i = 0) :
    ∑ i, f i = ∑ i : space C e, f i.val := by
  have m := Fintype.sum_subtype_add_sum_subtype (fun i => C.energy i = e) f
  have p : ∑ i : {i // C.energy i ≠ e}, f i.val = 0 :=
    sum_eq_zero fun i _ => z i.val i.property
  rw [p,add_zero] at m
  exact m.symm

theorem unit : vectors C h ∈ Frame (Fin d) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply,one_apply]
  by_cases a : C.energy i = C.energy j
  · let x : space C (C.energy j) := ⟨i,a⟩
    let y : space C (C.energy j) := ⟨j,rfl⟩
    have m := congrArg (fun B => B x y) (left (localFrame C h (C.energy j)))
    simp only [Matrix.mul_apply,one_apply,conjTranspose_apply] at m
    rw [restrict C (e := C.energy j) _ (by
      intro k n; simp [off C h n])]
    have eq : (x = y) ↔ i = j := Subtype.ext_iff
    simp only [eq] at m
    refine Eq.trans ?_ m
    exact sum_congr rfl fun k _ => by
      rw [conjTranspose_apply,within C h k.property a,within C h k.property rfl]
  rw [if_neg (fun e => a (congrArg C.energy e))]
  apply sum_eq_zero
  intro k _
  by_cases v : C.energy k = C.energy j
  · rw [conjTranspose_apply,off C h (show C.energy k ≠ C.energy i from
      fun q => a (q.symm.trans v)),star_zero,zero_mul]
  rw [off C h v,mul_zero]

def frame : Frame (Fin d) := ⟨_,unit C h⟩

theorem local_spec (e : ℝ) :
    slice C e M * (localFrame C h e).val =
      (localFrame C h e).val * D (localMass C h e) := by
  have q : slice C e M =
      (localFrame C h e).val * D (localMass C h e) * (localFrame C h e).valᴴ :=
    spec (positive C h e).isHermitian
  exact (congrArg (· * (localFrame C h e).val) q).trans
    (by rw [Matrix.mul_assoc,left,Matrix.mul_one])

theorem action (quiet : C.quiet M) :
    M * vectors C h = vectors C h * D (mass C h) := by
  ext i j
  rw [Matrix.mul_apply,D,mul_diagonal]
  rw [restrict C (e := C.energy j) _ (by intro k n; simp [off C h n])]
  by_cases a : C.energy i = C.energy j
  · have m := congrArg (fun B => B ⟨i,a⟩ ⟨j,rfl⟩) (local_spec C h (C.energy j))
    simp only [D,mul_diagonal] at m
    simp only [Matrix.mul_apply,slice,submatrix_apply] at m
    rw [within C h a rfl]
    refine Eq.trans ?_ m
    exact sum_congr rfl fun k _ => by rw [within C h k.property rfl]
  rw [off C h a,zero_mul]
  exact sum_eq_zero fun k _ => by
    rw [quiet i _ (fun m => a (m.trans k.property)),zero_mul]

theorem diagonalizes (quiet : C.quiet M) :
    (frame C h).valᴴ * M * (frame C h).val = D (mass C h) := by
  have a : M * (frame C h).val = (frame C h).val * D (mass C h) := action C h quiet
  rw [Matrix.mul_assoc,a,← Matrix.mul_assoc,left,Matrix.one_mul]

end
end ModularTime.Physical.Basis
