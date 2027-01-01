import Laden
import Stretched
import Mathlib.Analysis.InnerProductSpace.PiL2

/- Matter as it is: fermions, such as electrons, quarks and neutrinos. At a finite number of places there is a finite number of ways `s` in which they can occupy the places. So the universe has one wave function for each way, and the constraint also has a part that leads from one way to another: the fermions move from place to place, and act on the fields. This part is a matrix `Z`, which may depend on all other quantities.
   When the universe grows, this part dies out, and what is left are the masses. -/
namespace Fermions
open Kasner MeasureTheory Filter Metric Typical Bare Beats Flight Founded Drift Hubble Rescale Tame Mass Heavy Residue Solved Generate Byparts Extent Massive Laden Stretched
open scoped Topology InnerProductSpace ComplexConjugate

section room
variable {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B]

/-- One wave function for each way `s`. -/
abbrev Many (S B : Type*) [Fintype S] [Fintype B] : Type _ := PiLp 2 fun _ : S => State (volume : Measure (B → ℝ))

/-- All fermions are in the way `s`. -/
noncomputable def one (s : S) : State (volume : Measure (B → ℝ)) →ₗᵢ[ℂ] Many S B where
  toFun f := WithLp.toLp 2 fun r => if r = s then f else 0
  map_add' f g := PiLp.ext fun r => by
    show (if r = s then f + g else 0) = (if r = s then f else 0) + if r = s then g else 0
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' z f := PiLp.ext fun r => by
    show (if r = s then z • f else 0) = z • if r = s then f else 0
    split_ifs
    · rfl
    · rw [smul_zero]
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single s (fun r _ h => ?_) (fun n => absurd (Finset.mem_univ s) n)]
    · show ‖if s = s then f else 0‖ ^ 2 = _
      rw [if_pos rfl]
    · show ‖if r = s then f else 0‖ ^ 2 = 0
      rw [if_neg h, norm_zero]; norm_num

theorem one_same (s : S) (f : State (volume : Measure (B → ℝ))) : one s f s = f := if_pos rfl

theorem one_else {s r : S} (h : r ≠ s) (f : State (volume : Measure (B → ℝ))) : one s f r = 0 := if_neg h

/-- The constraint for all ways together. `A` is the constraint without the matrix `Z`. -/
noncomputable def mixed (A : ((B → ℝ) → ℂ) → (B → ℝ) → ℂ) (Z : S → S → (B → ℝ) → ℂ) (f : S → (B → ℝ) → ℂ) (s : S) (x : B → ℝ) : ℂ := A (f s) x + ∑ r, Z s r x * f r x

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- **An energy operator for this constraint**, as `Founded.Energy`. -/
structure Energy (j : Many S B →ₗᵢ[ℂ] J) (A : ((B → ℝ) → ℂ) → (B → ℝ) → ℂ) (Z : S → S → (B → ℝ) → ℂ) (V : ℝ → J →ₗᵢ[ℂ] J) : Prop where
  motion : Motion V
  acts : ∀ f g : Many S B, (∀ s, ContDiff ℝ 2 (f s)) → (∀ s x, g s x = mixed A Z (fun r => f r) s x) → HasDerivAt (fun t => V t (j f)) (-Complex.I • j g) 0

/-- **Time emerges** for this constraint, whichever energy operator one takes: there are states that never change, and in each of them almost all questions tell time and law for ever, and tell one time. -/
def Emerges (j : Many S B →ₗᵢ[ℂ] J) (A : ((B → ℝ) → ℂ) → (B → ℝ) → ℂ) (Z : S → S → (B → ℝ) → ℂ) : Prop :=
  ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (e : Energy j A Z V), (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V e.motion.add t x) = ψ x) ∧ Clocks V e.motion

/-! ### There is an energy operator -/

/-- The smooth states. -/
noncomputable def smooths (S B : Type*) [Fintype S] [Fintype B] : Submodule ℂ (Many S B) where
  carrier := {f | ∀ s, ContDiff ℝ 2 (f s)}
  zero_mem' _ := (contDiff_const : ContDiff ℝ 2 fun _ : B → ℝ => (0 : ℂ))
  add_mem' a b s := (a s).add (b s)
  smul_mem' _ _ h s := contDiff_const.mul (h s)

omit [DecidableEq S] in
theorem smooths_dense : Dense (smooths S B : Set (Many S B)) := by
  have := dense_pi (Set.univ : Set S) (s := fun _ => (smooth B : Set (State (volume : Measure (B → ℝ))))) fun _ _ => smooth_dense
  exact Dense.mono (fun f hf s => Set.mem_univ_pi.mp hf s) this

omit [DecidableEq S] in
theorem sum_part {R : Type*} (F : Finset R) (G : R → Many S B) (s : S) : (∑ i ∈ F, G i) s = ∑ i ∈ F, G i s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i F hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

/-- The part `s` of all smooth states. -/
noncomputable def nth (s : S) : smooths S B →ₗ[ℂ] smooth B where
  toFun f := ⟨f.1 s, f.2 s⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DecidableEq B] {P : B → B → (B → ℝ) → ℝ} {W : (B → ℝ) → ℝ} {Z : S → S → (B → ℝ) → ℂ}

/-- The constraint on the smooth states. -/
noncomputable def mixes (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (cZ : ∀ s r, Continuous (Z s r)) : smooths S B →ₗ[ℂ] Many S B :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ LinearMap.pi fun s => fluxed sP cW ∘ₗ nth s + ∑ r, Kasner.mul (cZ s r) ∘ₗ (smooth B).subtype ∘ₗ nth r

omit [DecidableEq S] in
theorem mixes_part (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (cZ : ∀ s r, Continuous (Z s r)) (f : smooths S B) (s : S) : mixes sP cW cZ f s = fluxed sP cW (nth s f) + ∑ r, Kasner.mul (cZ s r) (f.1 r) := by
  show (fluxed sP cW ∘ₗ nth s + ∑ r, Kasner.mul (cZ s r) ∘ₗ (smooth B).subtype ∘ₗ nth r) f = _
  rw [LinearMap.add_apply, LinearMap.sum_apply]; rfl

omit [DecidableEq S] in
theorem mixes_at (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (cZ : ∀ s r, Continuous (Z s r)) (f : smooths S B) (s : S) (x : B → ℝ) : mixes sP cW cZ f s x = mixed (flux P W) Z (fun r => f.1 r) s x := by
  rw [mixes_part, add_at, sum_state']; rfl

omit [DecidableEq S] in
/-- The constraint is symmetric when the matrix is. -/
theorem mixes_swap (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (cZ : ∀ s r, Continuous (Z s r)) (herm : ∀ s r x, conj (Z s r x) = Z r s x) (f g : smooths S B) : ⟪mixes sP cW cZ f, g.1⟫_ℂ = ⟪f.1, mixes sP cW cZ g⟫_ℂ := by
  have z : ∀ s r (a b : State (volume : Measure (B → ℝ))), ⟪Kasner.mul (cZ s r) a, b⟫_ℂ = ⟪a, Kasner.mul (cZ r s) b⟫_ℂ := fun s r a b => by
    rw [inner_eq, inner_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show conj (Z s r x * a x) * b x = conj (a x) * (Z r s x * b x)
    rw [map_mul, herm]; ring
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [mixes_part, inner_add_left, inner_add_right, sum_inner, inner_sum, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ => fluxed_swap even sP cW (nth s f) (nth s g)) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => z s r _ _

/-- The mirror image, which may also mix the ways, by a matrix `u`. -/
noncomputable def flips (u : S → S → ℂ) : Many S B →ₛₗ[starRingEnd ℂ] Many S B where
  toFun f := WithLp.toLp 2 fun s => ∑ r, u s r • mir B (f r)
  map_add' f g := PiLp.ext fun s => by
    show ∑ r, u s r • mir B (f r + g r) = ∑ r, u s r • mir B (f r) + ∑ r, u s r • mir B (g r)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [map_add, smul_add]
  map_smul' z f := PiLp.ext fun s => by
    show ∑ r, u s r • mir B (z • f r) = conj z • ∑ r, u s r • mir B (f r)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smulₛₗ, smul_comm]

omit [DecidableEq S] [DecidableEq B] in
theorem flips_part (u : S → S → ℂ) (f : Many S B) (s : S) : flips u f s = ∑ r, u s r • mir B (f r) := rfl

omit [DecidableEq S] [DecidableEq B] in
theorem flips_at (u : S → S → ℂ) (f : Many S B) (s : S) (x : B → ℝ) : flips u f s x = ∑ r, u s r * conj (f r x) := by
  rw [flips_part, sum_state']; rfl

omit [DecidableEq B] in
theorem flips_norm {u : S → S → ℂ} (one : ∀ r q, ∑ s, conj (u s r) * u s q = if r = q then 1 else 0) (f : Many S B) : ‖flips u f‖ = ‖f‖ := by
  have h : ⟪flips u f, flips u f⟫_ℂ = ∑ r, ⟪mir B (f r), mir B (f r)⟫_ℂ := by
    rw [PiLp.inner_apply]
    simp only [flips_part, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ q, ∑ s, u s r * (conj (u s q) * ⟪mir B (f q), mir B (f r)⟫_ℂ) = if q = r then ⟪mir B (f q), mir B (f r)⟫_ℂ else 0 := fun q => by
      rw [Finset.sum_congr rfl fun s _ => show _ = conj (u s q) * u s r * ⟪mir B (f q), mir B (f r)⟫_ℂ by ring, ← Finset.sum_mul, one]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]
  have h' : ((‖flips u f‖ ^ 2 : ℝ) : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    have n : ((‖flips u f‖ ^ 2 : ℝ) : ℂ) = ⟪flips u f, flips u f⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [n, h]
    have : ∀ r, ⟪mir B (f r), mir B (f r)⟫_ℂ = ((‖f r‖ ^ 2 : ℝ) : ℂ) := fun r => by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), mir_norm]; norm_cast
    rw [Finset.sum_congr rfl fun r _ => this r, ← Complex.ofReal_sum, ← PiLp.norm_sq_eq_of_L2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h')

omit [DecidableEq B] in
/-- One mirror image undoes the other. -/
theorem flips_flips {u v : S → S → ℂ} (inv : ∀ s q, ∑ r, u s r * conj (v r q) = if s = q then 1 else 0) (f : Many S B) : flips u (flips v f) = f := PiLp.ext fun s => ext fun x => by
  rw [flips_at]
  have e : ∀ r, u s r * conj (flips v f r x) = ∑ q, u s r * conj (v r q) * f q x := fun r => by
    rw [flips_at, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [map_mul, Complex.conj_conj, mul_assoc]
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm]
  have e' : ∀ q, ∑ r, u s r * conj (v r q) * f q x = if s = q then f q x else 0 := fun q => by
    rw [← Finset.sum_mul, inv]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun q _ => e' q, Finset.sum_ite_eq Finset.univ s, if_pos (Finset.mem_univ s)]

omit [DecidableEq S] [DecidableEq B] in
theorem flips_smooth (u : S → S → ℂ) {f : Many S B} (h : ∀ s, ContDiff ℝ 2 (f s)) (s : S) : ContDiff ℝ 2 (flips u f s) := by
  rw [show (flips u f s : (B → ℝ) → ℂ) = fun x => ∑ r, u s r * conj (f r x) from funext fun x => flips_at u f s x]
  exact ContDiff.sum fun r _ => contDiff_const.mul (mirror_smooth (h r))

/-- **There is an energy operator**, when the matrix is symmetric and the laws have a mirror image. The mirror image takes every number to its complex conjugate and mixes the ways by any matrix `u` that keeps lengths. Nothing is asked of what comes out when it is done twice. For electrons, reversing the motion twice gives a minus sign, and this is covered. -/
theorem exists_energy [CompleteSpace J] {j : Many S B →ₗᵢ[ℂ] J} (dense : DenseRange j) (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (cZ : ∀ s r, Continuous (Z s r)) (herm : ∀ s r x, conj (Z s r x) = Z r s x)
    {u : S → S → ℂ} (one : ∀ r q, ∑ s, conj (u s r) * u s q = if r = q then 1 else 0) (one' : ∀ s q, ∑ r, u s r * conj (u q r) = if s = q then 1 else 0) (image : ∀ s q x, ∑ r, Z s r x * u r q = ∑ r, u s r * conj (Z r q x)) : ∃ V, Energy j (flux P W) Z V := by
  obtain ⟨V, V0, Va, Vc, d⟩ := exists_motion dense smooths_dense (mixes sP cW cZ) (mixes_swap even sP cW cZ herm) (flips u) (flips fun s r => u r s) (flips_norm one)
    (flips_flips one') (flips_flips fun s q => by
      rw [show (if s = q then (1 : ℂ) else 0) = if q = s then 1 else 0 from if_congr eq_comm rfl rfl, ← one q s]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _)
    (fun f => flips_smooth u f.2) (fun f => flips_smooth _ f.2) fun f => PiLp.ext fun s => ext fun x => by
      rw [mixes_at, flips_at]
      have e : ∀ r, u s r * conj (mixes sP cW cZ f r x) = u s r * conj (flux P W (f.1 r) x) + ∑ q, u s r * conj (Z r q x) * conj (f.1 q x) := fun r => by
        rw [mixes_at]; unfold mixed
        rw [map_add, map_sum, mul_add, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun q _ => by rw [map_mul, mul_assoc])
      rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_add_distrib, Finset.sum_comm (f := fun r q => u s r * conj (Z r q x) * conj (f.1 q x))]
      unfold mixed
      refine congrArg₂ (· + ·) ?_ ?_
      · let g : S → smooth B := fun r => ⟨mirror (f.1 r), mirror_smooth (f.2 r)⟩
        have e1 : flux P W (flips u f.1 s) = fun x => fluxed sP cW (∑ r, u s r • g r) x := funext fun x => by
          show _ = flux P W (∑ r, u s r • g r).1 x
          rw [Submodule.coe_sum]; rfl
        rw [show flux P W (fun y => flips u f.1 s y) x = fluxed sP cW (∑ r, u s r • g r) x from congrFun e1 x, map_sum, sum_state']
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul]
        show u s r * flux P W (fun y => conj (f.1 r y)) x = _
        rw [flux_mirror]
      · have e2 : ∀ r, Z s r x * flips u f.1 r x = ∑ q, Z s r x * u r q * conj (f.1 q x) := fun r => by
          rw [flips_at, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by rw [mul_assoc]
        rw [Finset.sum_congr rfl fun r _ => e2 r, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, image]
  refine ⟨V, ⟨V0, Va, Vc⟩, fun f g fs hg => ?_⟩
  have := d ⟨f, fs⟩
  rwa [show mixes sP cW cZ ⟨f, fs⟩ = g from PiLp.ext fun s => ext fun x => (mixes_at sP cW cZ _ s x).trans (hg s x).symm] at this

/-! ### Laws without a mirror image -/

/-- The states of the first copy. -/
noncomputable def first : Many S B →ₗᵢ[ℂ] Many (S ⊕ S) B where
  toFun f := WithLp.toLp 2 (Sum.elim (fun s => f s) fun _ => 0)
  map_add' f g := PiLp.ext fun s => by
    rcases s with s | s
    · rfl
    · exact (add_zero _).symm
  map_smul' z f := PiLp.ext fun s => by
    rcases s with s | s
    · rfl
    · exact (smul_zero z).symm
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    show ∑ s, ‖f s‖ ^ 2 + ∑ _s : S, ‖(0 : State (volume : Measure (B → ℝ)))‖ ^ 2 = _
    simp

/-- The matrix for both copies. The second copy has the mirror image of the laws, and nothing leads from one copy to the other. -/
def both (Z : S → S → (B → ℝ) → ℂ) : S ⊕ S → S ⊕ S → (B → ℝ) → ℂ
  | Sum.inl s, Sum.inl r => Z s r
  | Sum.inr s, Sum.inr r => fun x => conj (Z s r x)
  | _, _ => fun _ => 0

/-- **There is an energy operator for every symmetric matrix, also when the laws have no mirror image**, if there is room for a second copy with the laws turned round. The constraint does not lead from one copy to the other. -/
theorem exists_wider [CompleteSpace J] {j : Many (S ⊕ S) B →ₗᵢ[ℂ] J} (dense : DenseRange j) (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (cZ : ∀ s r, Continuous (Z s r)) (herm : ∀ s r x, conj (Z s r x) = Z r s x) :
    ∃ V, Energy (j.comp first) (flux P W) Z V := by
  let u : S ⊕ S → S ⊕ S → ℂ := fun s r => if s.swap = r then 1 else 0
  have yes : ∀ s r, s.swap = r → u s r = 1 := fun s r h => if_pos h
  have no : ∀ {s r}, s.swap ≠ r → u s r = 0 := fun h => if_neg h
  obtain ⟨V, e⟩ := exists_energy dense even sP cW (Z := both Z)
    (fun s r => by
      rcases s with s | s <;> rcases r with r | r
      · exact cZ s r
      · exact continuous_const
      · exact continuous_const
      · exact Complex.continuous_conj.comp (cZ s r))
    (fun s r x => by
      rcases s with s | s <;> rcases r with r | r
      · exact herm s r x
      · exact map_zero _
      · exact map_zero _
      · exact congrArg conj (herm s r x))
    (u := u)
    (fun r q => by
      rw [Finset.sum_eq_single r.swap (fun s _ h => by rw [no fun e => h (by rw [← e, Sum.swap_swap]), map_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), yes r.swap r (Sum.swap_swap r), map_one, one_mul]
      exact if_congr (by rw [Sum.swap_swap]) rfl rfl)
    (fun s q => by
      rw [Finset.sum_eq_single s.swap (fun r _ h => by rw [no (Ne.symm h), zero_mul]) (fun h => absurd (Finset.mem_univ _) h), yes s _ rfl, one_mul]
      by_cases h : s = q
      · subst h; rw [yes s _ rfl, map_one, if_pos rfl]
      · rw [if_neg h, no fun e => h (by rw [← Sum.swap_swap q, e, Sum.swap_swap]), map_zero])
    (fun s q x => by
      rw [Finset.sum_eq_single q.swap (fun r _ h => by rw [no fun e => h (by rw [← e, Sum.swap_swap]), mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single s.swap (fun r _ h => by rw [no (Ne.symm h), zero_mul]) (fun h => absurd (Finset.mem_univ _) h), yes _ _ (Sum.swap_swap q), yes s _ rfl, mul_one, one_mul]
      rcases s with s | s <;> rcases q with q | q
      · exact (map_zero _).symm
      · exact (Complex.conj_conj _).symm
      · rfl
      · exact (map_zero _).symm)
  refine ⟨V, e.motion, fun f g fs hg => e.acts (first f) (first g) (fun s => ?_) fun s x => ?_⟩
  · rcases s with s | s
    · exact fs s
    · exact (contDiff_const : ContDiff ℝ 2 fun _ : B → ℝ => (0 : ℂ))
  · unfold mixed
    rw [Fintype.sum_sum_type]
    rcases s with s | s
    · show g s x = flux P W (f s) x + (∑ r, Z s r x * f r x + ∑ _r : S, 0 * 0)
      rw [hg]; simp [mixed]
    · show (0 : ℂ) = flux P W (fun _ => 0) x + (∑ r, 0 * f r x + ∑ r, conj (Z s r x) * 0)
      have z : flux P W (fun _ => 0) x = 0 := congrArg (fun h : State (volume : Measure (B → ℝ)) => h x) (map_zero (fluxed sP cW))
      rw [z]; simp

end room

/-! ### A state that never comes back -/

variable {I K S : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S] {a : K → I → ℝ} {P : I → I → (I → ℝ) → ℝ} {W : (I ⊕ K → ℝ) → ℝ} {T : (I → ℝ) → ℝ} {d : I → ℝ} {ζ : K → ℂ}

/-- What dies out along the path also does so when it is multiplied with the state that is carried along. -/
theorem fades_along (c : Sails a P W T d ζ) {F : (I ⊕ K → ℝ) → ℂ} (cF : Continuous F) (fast : ∀ r, Fast r d fun _ => F) {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 g) :
    ∃ R C : ℝ, 0 ≤ C ∧ ∀ t, R ≤ t → ‖Kasner.mul cF (sail c.phase.continuous d ζ g t)‖ ≤ C / t ^ 2 := by
  obtain ⟨r, r0, hr⟩ := far g
  have slow : Slow r d (ship (K := K) g d ζ) := ((part_mild 2 h g.2.2).mul ((cut_mild 2 table_smooth table_out).mul (bell_mild c.pos 2))).slow
  obtain ⟨R, C, R1, C0, b⟩ := swift ((fast r).mul_slow slow)
  refine ⟨R, C, C0, fun t ht => b t ht _ (fun y hy => ?_) fun y => ?_⟩
  · show F y * sail c.phase.continuous d ζ g t y = 0
    rw [sail_at, max_eq_left (R1.trans ht), ship_far hr hy (by linarith), zero_mul, mul_zero]
  · show ‖F y * sail c.phase.continuous d ζ g t y‖ = _
    rw [sail_at, max_eq_left (R1.trans ht), norm_mul, norm_mul, norm_mul, turned_norm, mul_one]

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {j : Many S (I ⊕ K) →ₗᵢ[ℂ] J} {Ŵ : (I ⊕ K → ℝ) → ℝ} {Z : S → S → (I ⊕ K → ℝ) → ℂ}

/-- **The fermions stay in one way** `s`, nearly. The part of the matrix that leads away from it dies out, and the rest is an energy like all others. -/
theorem reaches (c : Sails a P W T d ζ) (s : S) (eW : ∀ x, ((Ŵ x : ℝ) : ℂ) + Z s s x = W (swell a x)) (cŴ : Continuous Ŵ) (cZ : ∀ r r', Continuous (Z r r')) (fast : ∀ r, r ≠ s → ∀ ρ, Fast ρ d fun _ y => Z r s ((turn a).symm y))
    {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j (flux (all a P) Ŵ) Z V) : Reach c V (j.comp ((one s).comp (fitted a))) := fun g h => by
  have cZ' : ∀ r, Continuous fun y => Z r s ((turn a).symm y) := fun r => (cZ r s).comp (turn a).symm.continuous
  let f : ℝ → State (volume : Measure (I ⊕ K → ℝ)) := fun t => fitted a (sail c.phase.continuous d ζ g t)
  let q : ℝ → State (volume : Measure (I ⊕ K → ℝ)) := fun t => fitted a (lawed c h t)
  let rest : ℝ → Many S (I ⊕ K) := fun t => ∑ r ∈ Finset.univ.erase s, one r (Kasner.mul (cZ r s) (f t))
  have restat : ∀ t r, rest t r = if r = s then 0 else Kasner.mul (cZ r s) (f t) := fun t r => by
    have : rest t r = ∑ r' ∈ Finset.univ.erase s, one r' (Kasner.mul (cZ r' s) (f t)) r := sum_part _ _ r
    rw [this]
    split_ifs with hr
    · subst hr
      exact Finset.sum_eq_zero fun r' hr' => one_else (Finset.ne_of_mem_erase hr').symm _
    · rw [Finset.sum_eq_single r (fun r' _ hr' => one_else hr'.symm _) (fun n => absurd (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩) n), one_same]
  -- What the energy operator does to the state.
  have G : ∀ t, ∃ x : Dom V, ins V x = j (one s (f t)) ∧ gen V x = j (one s (q t) + rest t) := fun t => by
    have fs : ContDiff ℝ 2 (f t) := fit_smooth a (sail_smooth c.phase h t)
    have s₁ : ∀ r, ContDiff ℝ 2 (one s (f t) r) := fun r => by
      by_cases hr : r = s
      · subst hr; rw [one_same]; exact fs
      · rw [one_else hr]; exact (contDiff_const : ContDiff ℝ 2 fun _ : I ⊕ K → ℝ => (0 : ℂ))
    have s₂ : ∀ r x, (one s (q t) + rest t) r x = mixed (flux (all a P) Ŵ) Z (fun r => one s (f t) r) r x := fun r x => by
      have su : ∑ r', Z r r' x * one s (f t) r' x = Z r s x * f t x := by
        rw [Finset.sum_eq_single s (fun r' _ hr' => by rw [one_else hr']; exact mul_zero _) (fun n => absurd (Finset.mem_univ s) n), one_same]
      show (one s (q t) r + rest t r) x = flux (all a P) Ŵ (one s (f t) r) x + ∑ r', Z r r' x * one s (f t) r' x
      rw [su, restat, add_at]
      by_cases hr : r = s
      · subst hr
        rw [if_pos rfl, one_same, one_same]
        have w := fit_flux a (W := W) (Ŵ := fun x => W (swell a x)) c.factor (fun _ => rfl) (sail_smooth (d := d) (ζ := ζ) c.phase h t) x
        show q t x + 0 = _
        rw [add_zero, show q t x = flux (all a P) (fun x => W (swell a x)) (f t) x from w.symm]
        unfold flux
        rw [← eW x]; ring
      · rw [if_neg hr, one_else hr, one_else hr]
        have zero : flux (all a P) Ŵ (0 : State (volume : Measure (I ⊕ K → ℝ))) x = 0 := by
          have := congrArg (fun F : State (volume : Measure (I ⊕ K → ℝ)) => F x) (map_zero (fluxed (all_smooth a c.factor) cŴ))
          exact this
        rw [zero]; rfl
    obtain ⟨hx, gx⟩ := gen_eq (e.acts _ _ s₁ s₂)
    exact ⟨⟨_, hx⟩, rfl, gx⟩
  choose u hu Hu using G
  choose R C C0 b using fun r => (if hr : r = s then ⟨0, 0, le_rfl, fun _ _ n => absurd hr n⟩ else (fades_along c (cZ' r) (fast r hr) h).imp fun R => fun ⟨C, C0, b⟩ => ⟨C, C0, fun t ht _ => b t ht⟩ : ∃ R C : ℝ, 0 ≤ C ∧ ∀ t, R ≤ t → (r ≠ s → ‖Kasner.mul (cZ' r) (sail c.phase.continuous d ζ g t)‖ ≤ C / t ^ 2))
  refine ⟨u, ∑ r, |R r|, ∑ r, C r, Finset.sum_nonneg fun r _ => C0 r, hu, fun t ht => ?_⟩
  rw [Hu]
  show ‖j (one s (q t) + rest t) - j (one s (q t))‖ ≤ _
  rw [← map_sub, add_sub_cancel_left, j.norm_map, Finset.sum_div]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r hr => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun r => div_nonneg (C0 r) (sq_nonneg t)))
  have hr' := Finset.ne_of_mem_erase hr
  refine (le_of_eq (LinearIsometry.norm_map (one (S := S) (B := I ⊕ K) r) _)).trans ?_
  have fits : Kasner.mul (cZ r s) (f t) = fitted a (Kasner.mul (cZ' r) (sail c.phase.continuous d ζ g t)) := ext fun x => by
    show Z r s x * ((root a x : ℂ) * sail c.phase.continuous d ζ g t (swell a x)) = (root a x : ℂ) * (Z r s ((turn a).symm (swell a x)) * sail c.phase.continuous d ζ g t (swell a x))
    rw [show (turn a).symm (swell a x) = x from (turn a).symm_apply_apply x]; ring
  rw [fits, LinearIsometry.norm_map]
  exact b r t (((le_abs_self _).trans (Finset.single_le_sum (f := fun r => |R r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r))).trans ht) hr'

variable [CompleteSpace J]

/-- **Time for all ways together**, when there is a path in one of them. -/
theorem sails (c : Sails a P W T d ζ) (s : S) (eW : ∀ x, ((Ŵ x : ℝ) : ℂ) + Z s s x = W (swell a x)) (cŴ : Continuous Ŵ) (cZ : ∀ r r', Continuous (Z r r')) (fast : ∀ r, r ≠ s → ∀ ρ, Fast ρ d fun _ y => Z r s ((turn a).symm y)) : Emerges j (flux (all a P) Ŵ) Z := fun V e => by
  have re := reaches c s eW cŴ cZ fast e
  have m := e.motion
  have some := unchanging m.none m.add m.cont fun _ ε0 => null c re ε0
  obtain ⟨ψ, -, still⟩ := some
  obtain ⟨_, hx⟩ := away c re (world m.none m.add m.cont still)
  exact ⟨unchanging m.none m.add m.cont fun _ ε0 => null c re ε0, m.clocks hx⟩

variable {A L : Finset I} {p Λ : ℝ} {G₁ G₀ D : (I → ℝ) → ℝ}

/-- **Time in a universe with fermions**, a positive cosmological constant and heavy fields, in the time of clocks that are carried along with it.
    `E s` is the energy of the fermions at rest in the way `s`: the sum of their masses. The matrix `Z` holds all else that they do. It is symmetric, may depend on all other quantities, and dies out when the universe grows. -/
theorem emerges [Nonempty S] (c : Universe A L p Λ P G₁ G₀ D) {n : ℝ} (n0 : n < 0) (thin : Grows D (up A) n) (a : K → I → ℝ) {m : K → ℝ} (heavy : ∀ k, 4 * p * Λ * gain a k (up A) ^ 2 < m k ^ 2) {Y : (I ⊕ K → ℝ) → ℝ} (cY : Continuous Y) (weak : Weak a A Y)
    (E : S → ℝ) (cZ : ∀ s r, Continuous (Z s r)) (herm : ∀ s r x, conj (Z s r x) = Z r s x) (weakZ : ∀ s r, Weak a A fun x => ‖Z s r x‖) :
    Emerges j (flux (all a P) (full A a Λ G₁ G₀ D m Y)) fun s r x => (if s = r then (E s : ℂ) else 0) + Z s r x := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have re : ∀ x, (((Z s s x).re : ℝ) : ℂ) = Z s s x := fun x => Complex.conj_eq_iff_re.mp (herm s s x)
  have wY : Weak a A fun x => Y x + (Z s s x).re := weak.add <| by
    obtain ⟨F, i, f, B, i', C, q, N, u, g, l, b⟩ := weakZ s s
    exact ⟨F, i, f, B, i', C, q, N, u, g, l, fun x hx => by
      have := b x hx
      rw [abs_of_nonneg (norm_nonneg _)] at this
      exact (Complex.abs_re_le_norm _).trans this⟩
  have cF : Continuous (full A a Λ G₁ G₀ D m Y) := full_cont c.curve.continuous c.rest.continuous c.cont cY
  obtain ⟨v, v0, T, ζ, sa⟩ := carried (c.more (E s)) n0 thin a heavy (cY.add (Complex.continuous_re.comp (cZ s s))) wY
  refine sails sa s (fun x => ?_) cF (fun r r' => continuous_const.add (cZ r r')) fun r hr ρ => ?_
  · refine Eq.trans ?_ (congrArg (fun y : ℝ => (y : ℂ)) (full_eq (A := A) (a := a) Λ G₁ (fun x => G₀ x + E s) D m (fun x => Y x + (Z s s x).re) x))
    rw [if_pos rfl]
    unfold full Hubble.energy
    push_cast
    rw [re]; ring
  · simp only [if_neg hr, zero_add]
    intro N
    obtain ⟨C, C0, b⟩ := (weakZ r s).fast v0 ρ N
    refine ⟨C, C0, ?_⟩
    filter_upwards [b] with t b y hy
    have := b y hy
    rwa [Complex.norm_real, norm_norm] at this

#print axioms exists_energy
#print axioms exists_wider
#print axioms fades_along
#print axioms reaches
#print axioms sails
#print axioms emerges
end Fermions
