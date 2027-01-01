import Pairsums

/- **The rules of counting with quanta.** `out k` takes one quantum out of the wave `k`, `into k` puts one in, `on B` is the quantity `B` of the matter, and `count f` adds up the quanta, each with the weight `f k`. `Rules` lists how these operations go together, on a space with an inner product on which all of them are defined. Everything here follows from this list. `whole` is the energy of matter and light minus the number `E`, so a state without time is a state that `whole` takes to zero. -/
namespace Fieldrules
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

/-- **The rules.** -/
structure Rules (κ W V : Type*) [DecidableEq κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  out : κ → V →ₗ[ℂ] V
  into : κ → V →ₗ[ℂ] V
  on : (W →L[ℂ] W) → V →ₗ[ℂ] V
  count : (κ → ℝ) → V →ₗ[ℂ] V
  move : ∀ k u v, ⟪into k u, v⟫_ℂ = ⟪u, out k v⟫_ℂ
  out_out : ∀ k l v, out k (out l v) = out l (out k v)
  into_into : ∀ k l v, into k (into l v) = into l (into k v)
  out_into : ∀ k l v, out k (into l v) = into l (out k v) + if k = l then v else 0
  on_add : ∀ A B v, on (A + B) v = on A v + on B v
  on_sub : ∀ A B v, on (A - B) v = on A v - on B v
  on_mul : ∀ A B v, on (A * B) v = on A (on B v)
  on_star : ∀ B u v, ⟪on (adjoint B) u, v⟫_ℂ = ⟪u, on B v⟫_ℂ
  on_le : ∀ B v, ‖on B v‖ ≤ ‖B‖ * ‖v‖
  on_out : ∀ B k v, on B (out k v) = out k (on B v)
  on_into : ∀ B k v, on B (into k v) = into k (on B v)
  count_out : ∀ f k v, count f (out k v) = out k (count f v) - (f k : ℂ) • out k v
  count_into : ∀ f k v, count f (into k v) = into k (count f v) + (f k : ℂ) • into k v
  count_on : ∀ f B v, count f (on B v) = on B (count f v)
  count_count : ∀ f g v, count f (count g v) = count g (count f v)
  count_sym : ∀ f u v, ⟪count f u, v⟫_ℂ = ⟪u, count f v⟫_ℂ

variable {κ W V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup V] [InnerProductSpace ℂ V] (G : Rules κ W V)

/-- A sum over the waves, with the numbers `p` for a quantum less and `q` for a quantum more. -/
noncomputable def wave (p q : κ → ℝ) : V →ₗ[ℂ] V := ∑ k, ((p k : ℂ) • G.out k + (q k : ℂ) • G.into k)

theorem wave_at (p q : κ → ℝ) (v : V) : wave G p q v = ∑ k, ((p k : ℂ) • G.out k v + (q k : ℂ) • G.into k v) := by
  simp only [wave, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply]

theorem wave_star (p q : κ → ℝ) (u v : V) : ⟪wave G p q u, v⟫_ℂ = ⟪u, wave G q p v⟫_ℂ := by
  rw [wave_at, wave_at, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have m : ⟪G.out k u, v⟫_ℂ = ⟪u, G.into k v⟫_ℂ := by rw [← inner_conj_symm, ← G.move, inner_conj_symm]
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, G.move, m, Complex.conj_ofReal, Complex.conj_ofReal, add_comm]

theorem on_wave (B : W →L[ℂ] W) (p q : κ → ℝ) (v : V) : G.on B (wave G p q v) = wave G p q (G.on B v) := by
  rw [wave_at, wave_at, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_add, map_smul, map_smul, G.on_out, G.on_into]

/-- The two orders of two sums over the waves differ by a number. -/
theorem wave_wave (p q p' q' : κ → ℝ) (v : V) : wave G p q (wave G p' q' v) = wave G p' q' (wave G p q v) + ((∑ k, (p k * q' k - q k * p' k) : ℝ) : ℂ) • v := by
  have l : wave G p q (wave G p' q' v) = ∑ k, ∑ i, ((p k : ℂ) • (p' i : ℂ) • G.out k (G.out i v) + (p k : ℂ) • (q' i : ℂ) • G.out k (G.into i v) + ((q k : ℂ) • (p' i : ℂ) • G.into k (G.out i v) + (q k : ℂ) • (q' i : ℂ) • G.into k (G.into i v))) := by
    rw [wave_at]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wave_at, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add, map_smul, smul_add]
  have r : wave G p' q' (wave G p q v) = ∑ k, ∑ i, ((p' i : ℂ) • (p k : ℂ) • G.out i (G.out k v) + (p' i : ℂ) • (q k : ℂ) • G.out i (G.into k v) + ((q' i : ℂ) • (p k : ℂ) • G.into i (G.out k v) + (q' i : ℂ) • (q k : ℂ) • G.into i (G.into k v))) := by
    rw [Finset.sum_comm, wave_at]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wave_at, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add, map_smul, smul_add]
  have s : ((∑ k, (p k * q' k - q k * p' k) : ℝ) : ℂ) • v = ∑ k, ∑ i, if k = i then ((p k * q' i - q k * p' i : ℝ) : ℂ) • v else 0 := by
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq Finset.univ k, if_pos (Finset.mem_univ k)]
  rw [l, r, s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [G.out_out k i, G.into_into k i, G.out_into k i, G.out_into i k]
  by_cases e : k = i
  · subst e
    simp only [if_true]
    push_cast
    module
  · rw [if_neg e, if_neg (Ne.symm e), if_neg e]
    module

theorem count_wave (f p q : κ → ℝ) (v : V) : G.count f (wave G p q v) = wave G p q (G.count f v) + wave G (fun k => -f k * p k) (fun k => f k * q k) v := by
  rw [wave_at, wave_at, wave_at, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, map_smul, map_smul, G.count_out, G.count_into]
  push_cast
  module

theorem wave_le (p q : κ → ℝ) (v : V) : ‖wave G p q v‖ ≤ ∑ k, (|p k| * ‖G.out k v‖ + |q k| * ‖G.into k v‖) := by
  rw [wave_at]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_add_le _ _).trans (le_of_eq ?_))
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

theorem wave_add (p q p' q' : κ → ℝ) (v : V) : wave G (fun k => p k + p' k) (fun k => q k + q' k) v = wave G p q v + wave G p' q' v := by
  rw [wave_at, wave_at, wave_at, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  module

theorem wave_smul (c : ℝ) (p q : κ → ℝ) (v : V) : wave G (fun k => c * p k) (fun k => c * q k) v = (c : ℂ) • wave G p q v := by
  rw [wave_at, wave_at, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  module

/-- One wave alone. -/
theorem wave_one (k : κ) (b : ℝ) (v : V) : wave G (fun i => if i = k then b else 0) (fun _ => 0) v = (b : ℂ) • G.out k v := by
  rw [wave_at, Finset.sum_eq_single k (fun i _ ne => by rw [if_neg ne]; simp) (fun no => absurd (Finset.mem_univ k) no), if_pos rfl]
  simp

/-- **The energy of matter and light, minus `E`.** The matter has the energy `h` and acts on the wave `k` by `r k` times `d`. -/
noncomputable def whole (f : κ → ℝ) (h d : W →L[ℂ] W) (r : κ → ℝ) (E : ℝ) : V →ₗ[ℂ] V := G.count f + G.on h + G.on d ∘ₗ wave G r r - (E : ℂ) • LinearMap.id

variable {G} {f : κ → ℝ} {h d : W →L[ℂ] W} {r : κ → ℝ} {E : ℝ}

theorem whole_at (v : V) : whole G f h d r E v = G.count f v + G.on h v + G.on d (wave G r r v) - (E : ℂ) • v := rfl

omit [Fintype κ] in
theorem on_sym {B : W →L[ℂ] W} (sym : adjoint B = B) (u v : V) : ⟪G.on B u, v⟫_ℂ = ⟪u, G.on B v⟫_ℂ := by
  have := G.on_star B u v
  rwa [sym] at this

theorem whole_sym (hh : adjoint h = h) (hd : adjoint d = d) (u v : V) : ⟪whole G f h d r E u, v⟫_ℂ = ⟪u, whole G f h d r E v⟫_ℂ := by
  rw [whole_at, whole_at, inner_sub_left, inner_sub_right, inner_add_left, inner_add_left, inner_add_right, inner_add_right, G.count_sym, on_sym hh, on_sym hd, wave_star, on_wave, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- **What the whole energy does to a quantity of the matter times a sum over the waves.** -/
theorem whole_on_wave (B : W →L[ℂ] W) (p q : κ → ℝ) (v : V) :
    whole G f h d r E (G.on B (wave G p q v)) = G.on B (wave G p q (whole G f h d r E v)) + G.on (h * B - B * h) (wave G p q v) + G.on B (wave G (fun k => -f k * p k) (fun k => f k * q k) v) + G.on (d * B - B * d) (wave G r r (wave G p q v)) + ((∑ k, (r k * q k - r k * p k) : ℝ) : ℂ) • G.on (B * d) v := by
  have c := wave_wave G r r p q v
  have e1 : G.count f (G.on B (wave G p q v)) = G.on B (wave G p q (G.count f v)) + G.on B (wave G (fun k => -f k * p k) (fun k => f k * q k) v) := by rw [G.count_on, count_wave, map_add]
  have e2 : G.on h (G.on B (wave G p q v)) = G.on (h * B - B * h) (wave G p q v) + G.on B (wave G p q (G.on h v)) := by
    rw [G.on_sub, G.on_mul, G.on_mul, ← on_wave, sub_add_cancel]
  have e3 : G.on d (wave G r r (G.on B (wave G p q v))) = G.on (d * B - B * d) (wave G r r (wave G p q v)) + G.on B (wave G p q (G.on d (wave G r r v))) + ((∑ k, (r k * q k - r k * p k) : ℝ) : ℂ) • G.on (B * d) v := by
    rw [← on_wave G B r r, ← G.on_mul, G.on_sub, ← on_wave G d p q, ← G.on_mul B d, G.on_mul B d v, c, map_add (G.on (B * d)), map_smul (G.on (B * d)), ← G.on_mul B d v]
    abel
  rw [whole_at, e1, e2, e3, whole_at]
  simp only [map_add, map_sub, map_smul]
  abel

/-- **What the whole energy does to a quantity of the matter.** -/
theorem whole_on (B : W →L[ℂ] W) (v : V) : whole G f h d r E (G.on B v) = G.on B (whole G f h d r E v) + G.on (h * B - B * h) v + G.on (d * B - B * d) (wave G r r v) := by
  rw [whole_at, whole_at, G.count_on, G.on_sub, G.on_sub, G.on_mul, G.on_mul, G.on_mul, G.on_mul, ← on_wave]
  simp only [map_add, map_sub, map_smul]
  abel

/-- One quantum less in the wave `k`. -/
theorem whole_out (k : κ) (v : V) : whole G f h d r E (G.out k v) = G.out k (whole G f h d r E v) - (f k : ℂ) • G.out k v - (r k : ℂ) • G.on d v := by
  have c := wave_wave G r r (fun i => if i = k then 1 else 0) (fun _ => 0) v
  have s : ∑ i, (r i * (fun _ => (0 : ℝ)) i - r i * (fun i => if i = k then (1 : ℝ) else 0) i) = -r k := by
    simp
  rw [s] at c
  simp only [wave_one, Complex.ofReal_one, one_smul] at c
  rw [whole_at, whole_at, G.count_out, G.on_out, c]
  simp only [map_add, map_sub, map_smul]
  rw [G.on_out]
  push_cast
  module

/-- **To count the quanta with other weights.** -/
theorem whole_count (w : κ → ℝ) (v : V) : whole G f h d r E (G.count w v) = G.count w (whole G f h d r E v) + G.on d (wave G (fun k => w k * r k) (fun k => -(w k * r k)) v) := by
  have c := count_wave G w r r v
  have n : wave G (fun k => -w k * r k) (fun k => w k * r k) v = -wave G (fun k => w k * r k) (fun k => -(w k * r k)) v := by
    have := wave_smul G (-1) (fun k => w k * r k) (fun k => -(w k * r k)) v
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] at this
    rw [← this]
    congr 2
    · funext k; ring
    · funext k; ring
  rw [n] at c
  have c' : wave G r r (G.count w v) = G.count w (wave G r r v) + wave G (fun k => w k * r k) (fun k => -(w k * r k)) v := by rw [c]; abel
  rw [whole_at, whole_at, c', G.count_count f w]
  simp only [map_add, map_sub, map_smul, G.count_on]
  abel

#print axioms wave_at
#print axioms wave_star
#print axioms on_wave
#print axioms wave_wave
#print axioms count_wave
#print axioms wave_le
#print axioms wave_add
#print axioms wave_smul
#print axioms wave_one
#print axioms whole_at
#print axioms on_sym
#print axioms whole_sym
#print axioms whole_on_wave
#print axioms whole_on
#print axioms whole_out
#print axioms whole_count
end Fieldrules
