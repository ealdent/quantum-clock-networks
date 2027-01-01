import Norelation

/- **The projection on all relations between the parts of a solution moves by Schrödinger's equation.** The relations at one time span a space. `onto` is the projection on this space. Its numbers are fractions of finite sums of overtones (`table_at`). It changes by the commutator with energy and force (`onto_moves`). -/
namespace Ontorows
open Matrix Polynomial Steadypart Wavesums Norelation

variable {ι : Type*} [Fintype ι] {h d : Matrix ι ι ℂ} {f σ : ℝ} {ψ : ℝ → ι → ℂ} {T : Set ℝ}

/-- The projection on the rows of `A`. -/
noncomputable def onto {ρ : ℕ} (A : Matrix (Fin ρ) ι ℂ) : Matrix ι ι ℂ := Aᴴ * (A * Aᴴ)⁻¹ * A

theorem onto_right {ρ : ℕ} {A : Matrix (Fin ρ) ι ℂ} (ne : (A * Aᴴ).det ≠ 0) : A * onto A = A := by
  rw [onto, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ne), Matrix.one_mul]

theorem onto_twice {ρ : ℕ} {A : Matrix (Fin ρ) ι ℂ} (ne : (A * Aᴴ).det ≠ 0) : onto A * onto A = onto A := by
  nth_rewrite 1 [onto]
  rw [Matrix.mul_assoc, onto_right ne, onto]

theorem onto_self {ρ : ℕ} (A : Matrix (Fin ρ) ι ℂ) : (onto A)ᴴ = onto A := by
  rw [onto, conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype ι] in
theorem total_self (hh : hᴴ = h) (hd : dᴴ = d) (f σ t : ℝ) : (total h d f σ t)ᴴ = total h d f σ t := by
  rw [total, conjTranspose_add, conjTranspose_smul, hh, hd, Complex.star_def, Complex.conj_ofReal]

/-- The times in `T` at which the list is independent. -/
def good (T : Set ℝ) {ρ : ℕ} (V : Matrix (Fin ρ) ι (Sums f)) : Set ℝ := T ∩ {t | (now V t * (now V t)ᴴ).det ≠ 0}

theorem good_open (oT : IsOpen T) {ρ : ℕ} (V : Matrix (Fin ρ) ι (Sums f)) : IsOpen (good T V) := by
  obtain ⟨g, hg⟩ := moves (gram V).det
  have c : Continuous ((gram V).det : ℝ → ℂ) := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have e : good T V = T ∩ {t | ((gram V).det : ℝ → ℂ) t ≠ 0} := by ext t; rw [good, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_setOf_eq, det_at]
  rw [e]
  exact oT.inter (isOpen_ne.preimage c)

/-- The projection, times the determinant, as sums of overtones. -/
noncomputable def table {ρ : ℕ} (V : Matrix (Fin ρ) ι (Sums f)) : Matrix ι ι (Sums f) := (V.map bar)ᵀ * (gram V).adjugate * V

theorem table_at {ρ : ℕ} (V : Matrix (Fin ρ) ι (Sums f)) {t : ℝ} (ht : t ∈ good T V) (i j : ι) : (table V i j : ℝ → ℂ) t = ((gram V).det : ℝ → ℂ) t * onto (now V t) i j := by
  have e : (table V).map (at_time t) = (now V t * (now V t)ᴴ).det • onto (now V t) := by
    rw [table, Matrix.map_mul, Matrix.map_mul, now_bar]
    have a : (gram V).adjugate.map (at_time t) = (now V t * (now V t)ᴴ).adjugate := by
      rw [← gram_at]
      exact RingHom.map_adjugate _ _
    rw [a, onto, inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ht.2, one_smul, now]
  rw [det_at]
  exact congrFun (congrFun e i) j

/-- The rate of a projection on rows, if the rows move by `H` up to mixtures of themselves. -/
theorem rate {ρ : ℕ} {A G : Matrix (Fin ρ) ι ℂ} {Y : Matrix ι (Fin ρ) ℂ} {Q Q' H : Matrix ι ι ℂ} (hY : Q = Y * A) (GQ : G * Q = G) (one : (G + Complex.I • (A * H)) * Q + A * Q' = G + Complex.I • (A * H)) (selfQ : Qᴴ = Q) (selfQ' : Q'ᴴ = Q') (selfH : Hᴴ = H) (five : Q' = Q' * Q + Q * Q') : Q' = -Complex.I • (H * Q - Q * H) := by
  have two : A * Q' = Complex.I • (A * H - A * H * Q) := by
    rw [Matrix.add_mul, GQ, Matrix.smul_mul, add_assoc] at one
    rw [smul_sub]
    exact eq_sub_of_add_eq' (add_left_cancel one)
  have three : Q * Q' = Complex.I • (Q * H - Q * H * Q) := by
    have e : ∀ X : Matrix ι ι ℂ, Q * X = Y * (A * X) := fun X => by rw [← Matrix.mul_assoc, ← hY]
    rw [e Q', two, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc A H Q, ← e, ← e, Matrix.mul_assoc]
  have four : Q' * Q = -Complex.I • (H * Q - Q * H * Q) := by
    have k := congrArg conjTranspose three
    rw [conjTranspose_mul, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, selfQ, selfQ', selfH, Complex.star_def, Complex.conj_I] at k
    rw [k, Matrix.mul_assoc]
  rw [five, three, four, neg_smul, neg_smul, smul_sub, smul_sub, smul_sub]
  abel

/-- **The projection on all relations moves by Schrödinger's equation.** -/
theorem onto_moves (oT : IsOpen T) (hh : hᴴ = h) (hd : dᴴ = d) (sol : Goes h d f σ ψ) {ρ : ℕ} {V : Matrix (Fin ρ) ι (Sums f)} (kv : ∀ r, Kills T ψ (V r))
    (all : ∀ u : ι → Sums f, Kills T ψ u → ∀ t ∈ T, (now V t * (now V t)ᴴ).det ≠ 0 → ∃ c : Fin ρ → ℂ, (fun i => (u i : ℝ → ℂ) t) = c ᵥ* now V t) {t : ℝ} (ht : t ∈ good T V) :
    Moves (fun t => onto (now V t)) (-Complex.I • (total h d f σ t * onto (now V t) - onto (now V t) * total h d f σ t)) t := by
  have near : ∀ᶠ s in nhds t, s ∈ good T V := (good_open oT V).mem_nhds ht
  set H := total h d f σ t
  set A := now V t with hA
  set Q := onto A with hQ
  -- the rate exists
  obtain ⟨g, hg⟩ := moves (gram V).det
  choose b hb using fun i j => moves (table V i j)
  have dne : ((gram V).det : ℝ → ℂ) t ≠ 0 := by rw [det_at]; exact ht.2
  obtain ⟨Q', m⟩ : ∃ Q', Moves (fun t => onto (now V t)) Q' t := by
    refine ⟨Matrix.of fun i j => _, fun i j => (((hb i j t).mul ((hasDerivAt_inv dne).comp t (hg t))).congr_of_eventuallyEq ?_)⟩
    filter_upwards [near] with s hs
    have sne : ((gram V).det : ℝ → ℂ) s ≠ 0 := by rw [det_at]; exact hs.2
    rw [Pi.mul_apply, Function.comp, table_at V hs, mul_comm, inv_mul_cancel_left₀ sne]
  -- the rate of the list
  choose v kv' hv using fun r => kills_next oT sol (kv r)
  choose Γ hΓ using fun r => all (v r) (kv' r) t ht.1 ht.2
  have mV : Moves (now V) (Matrix.of Γ * A + Complex.I • (A * H)) t := fun r i => by
    refine (hv r t i).congr_deriv ?_
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply, congrFun (hΓ r) i]
    rfl
  have one : (Matrix.of Γ * A + Complex.I • (A * H)) * Q + A * Q' = Matrix.of Γ * A + Complex.I • (A * H) := by
    refine (mV.mul m).same (fun r i => (mV r i).congr_of_eventuallyEq ?_)
    filter_upwards [near] with s hs
    exact congrFun (congrFun (onto_right hs.2) r) i
  have selfQ : Qᴴ = Q := onto_self A
  have selfQ' : Q'ᴴ = Q' := by
    have k := m.turned
    rw [show (fun t => (onto (now V t))ᴴ) = fun t => onto (now V t) from funext fun s => onto_self _] at k
    exact k.same m
  have five : Q' = Q' * Q + Q * Q' := by
    have k := m.mul m
    exact m.same fun i j => (k i j).congr_of_eventuallyEq (near.mono fun s hs => (congrFun (congrFun (onto_twice hs.2) i) j).symm)
  have six := rate (Q := Q) (Y := Aᴴ * (A * Aᴴ)⁻¹) rfl (by rw [Matrix.mul_assoc, onto_right ht.2]) one selfQ selfQ' (total_self hh hd f σ t) five
  rw [← six]
  exact m

#print axioms onto_right
#print axioms onto_twice
#print axioms onto_self
#print axioms total_self
#print axioms good_open
#print axioms table_at
#print axioms rate
#print axioms onto_moves
end Ontorows
