import Ontorows

/- **The course of the matter in one wave fixes its own law, for any finite number of levels.** Two things are asked of the matter. No quantity that the coupling `d` conserves has the square zero, except zero. This holds if the values of `d` are all different. And only numbers commute with both the energy `h` and the coupling `d`. Then the parts of a solution have no relation whose coefficients are finite sums of overtones of the wave (`no_relation`). So a second law for the same course is the same law (`one_law`). The reason: the projection on all relations does not move and is conserved by `h` and `d`, so it is zero or everything, and it cannot be everything. -/
namespace Levelslaw
open Matrix Polynomial Steadypart Wavesums Norelation Ontorows

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h d : Matrix ι ι ℂ} {f σ : ℝ} {ψ : ℝ → ι → ℂ} {T : Set ℝ}

/-- **No relation.** The matter has any finite number of levels, the energy `h`, and feels one wave by the quantity `d`. Nothing is conserved by `h` and `d` together, and no quantity that `d` conserves has the square zero (`Sharp`). Then no solution of Schrödinger's equation, except zero, keeps a linear relation between its parts whose coefficients are finite sums of overtones of the wave. A relation that holds for a short time `T` is already excluded. -/
theorem no_relation (f0 : f ≠ 0) (σ0 : σ ≠ 0) (hh : hᴴ = h) (hd : dᴴ = d) (sharp : Sharp d) (free : Nothing h d) (sol : Goes h d f σ ψ) (oT : IsOpen T) (neT : T.Nonempty) (some : ∀ t ∈ T, ψ t ≠ 0) (u : ι → ℝ → ℂ) (hu : ∀ i, u i ∈ Sums f) (rel : ∀ t ∈ T, ∑ i, u i t * ψ t i = 0) (i : ι) (t : ℝ) : u i t = 0 := by
  obtain ⟨ρ, V, kv, ⟨t₀, mt₀, dt₀⟩, all⟩ := largest neT ψ f
  have ht₀ : t₀ ∈ good T V := ⟨mt₀, dt₀⟩
  have o := good_open oT V
  have ne : (good T V).Nonempty := ⟨t₀, ht₀⟩
  obtain ⟨n, hn⟩ := together (fun x : Option (ι × ι) => x.elim (gram V).det fun y => table V y.1 y.2)
  obtain ⟨q, hq⟩ := hn none
  have hB : ∀ i j, ∃ p : ℂ[X], ∀ t, wave f t ^ n * (table V i j : ℝ → ℂ) t = p.eval (wave f t) := fun i j => hn (Option.some (i, j))
  choose B hB using hB
  simp only [Option.elim] at hq
  have val : ∀ t ∈ good T V, ∀ i j, (B i j).eval (wave f t) = q.eval (wave f t) * onto (now V t) i j := fun t ht i j => by
    rw [← hB, ← hq, table_at V ht, mul_assoc]
  have qne : ∀ t ∈ good T V, q.eval (wave f t) ≠ 0 := fun t ht => by
    rw [← hq, det_at]
    exact mul_ne_zero (pow_ne_zero n (wave_ne f t)) ht.2
  have valm : ∀ t ∈ good T V, (Matrix.of B).map (evalRingHom (wave f t)) = q.eval (wave f t) • onto (now V t) := fun t ht => by
    ext i j
    exact val t ht i j
  have part : Part h d (f : ℂ) (σ : ℂ) q (Matrix.of B) := by
    refine ⟨fun z => qne t₀ ht₀ (by rw [z, eval_zero]), ?_, ?_⟩
    · ext1 i j
      refine same f0 o ne fun t ht => ?_
      have e : ((Matrix.of B) * (Matrix.of B)).map (evalRingHom (wave f t)) = (q • Matrix.of B).map (evalRingHom (wave f t)) := by
        rw [Matrix.map_mul, at_point, valm t ht, Matrix.smul_mul, Matrix.mul_smul, onto_twice ht.2]
      exact congrFun (congrFun e i) j
    · ext1 i j
      refine same f0 o ne fun t ht => ?_
      have near : ∀ᶠ s in nhds t, s ∈ good T V := o.mem_nhds ht
      set z := wave f t
      set Q := onto (now V t)
      set H := total h d f σ t with hH
      have L : (whole h d σ).map (evalRingHom z) = z • H := by
        rw [whole_eval, ← wave_cos, hH, total, smul_add, smul_smul]
        congr 2
        push_cast
        ring
      have rate : (B i j).derivative.eval z * (Complex.I * f * z) = q.derivative.eval z * (Complex.I * f * z) * Q i j + q.eval z * (-Complex.I * ((H * Q) i j - (Q * H) i j)) := by
        have a := ((B i j).hasDerivAt z).comp t (wave_moves f t)
        have b := ((q.hasDerivAt z).comp t (wave_moves f t)).mul (onto_moves oT hh hd sol kv all ht i j)
        refine (a.congr_of_eventuallyEq ?_).unique b
        filter_upwards [near] with s hs
        exact (val s hs i j).symm
      have e : ((whole h d σ * Matrix.of B - Matrix.of B * whole h d σ).map (evalRingHom z)) = (q.eval z * z) • (H * Q - Q * H) := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, valm t ht, L, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm z, ← smul_sub]
      have e' := congrFun (congrFun e i) j
      rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_apply, coe_evalRingHom] at e'
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, eval_mul, eval_add, e', map_apply, of_apply, eval_C, eval_pow, eval_X]
      rw [val t ht i j]
      have I2 := Complex.I_sq
      linear_combination (Complex.I * z * q.eval z) * rate + (f * z ^ 2 * q.eval z * (q.derivative.eval z * Q i j - (B i j).derivative.eval z) - z * (q.eval z) ^ 2 * ((H * Q) i j - (Q * H) i j)) * I2
  obtain ⟨c, hc, ch, cd⟩ := steady (by exact_mod_cast f0) (by exact_mod_cast σ0) sharp part
  have still : ∀ t ∈ good T V, onto (now V t) = c := fun t ht => by
    ext i j
    have e := congrArg (fun p => p.eval (wave f t)) (congrFun (congrFun hc i) j)
    simp only [of_apply, smul_apply, smul_eq_mul, map_apply, eval_mul, eval_C] at e
    rw [val t ht i j] at e
    exact mul_left_cancel₀ (qne t ht) e
  obtain ⟨x, hx⟩ := free c ch cd
  have x0 : x = 0 := by
    have a : now V t₀ *ᵥ ψ t₀ = 0 := funext fun r => kv r t₀ mt₀
    have b : onto (now V t₀) *ᵥ ψ t₀ = 0 := by rw [onto, ← mulVec_mulVec, a, mulVec_zero]
    rw [still t₀ ht₀, hx, smul_mulVec, one_mulVec] at b
    exact (smul_eq_zero.mp b).resolve_right (some t₀ mt₀)
  refine always f0 o ne (hu i) (fun t ht => ?_) t
  have v0 : now V t = 0 := by rw [← onto_right ht.2, still t ht, hx, x0, zero_smul, Matrix.mul_zero]
  obtain ⟨w, hw⟩ := all (fun i => ⟨u i, hu i⟩) rel t ht.1 ht.2
  rw [v0, vecMul_zero] at hw
  exact congrFun hw i

/-- **One law.** Let `M` and `D` be the differences between a second law and the true one. If the second law also gives the course `ψ` for a short time, then `M` and `D` are zero. The number by which energies may be shifted is part of `M`. Nothing is assumed about `M` and `D`. -/
theorem one_law (f0 : f ≠ 0) (σ0 : σ ≠ 0) (hh : hᴴ = h) (hd : dᴴ = d) (sharp : Sharp d) (free : Nothing h d) (sol : Goes h d f σ ψ) (oT : IsOpen T) (neT : T.Nonempty) (some : ∀ t ∈ T, ψ t ≠ 0) {M D : Matrix ι ι ℂ} (rel : ∀ t ∈ T, (M + ((2 * Real.cos (f * t) : ℝ) : ℂ) • D) *ᵥ ψ t = 0) : M = 0 ∧ D = 0 := by
  have k : ∀ i j t, M i j + ((2 * Real.cos (f * t) : ℝ) : ℂ) * D i j = 0 := fun i j t => by
    refine no_relation f0 σ0 hh hd sharp free sol oT neT some (fun j t => M i j + ((2 * Real.cos (f * t) : ℝ) : ℂ) * D i j) (fun j => ?_) (fun t ht => congrFun (rel t ht) i) j t
    have c := cos_mem f 1
    simp only [mul_one] at c
    exact add_mem ((Sums f).algebraMap_mem (M i j)) (mul_mem c ((Sums f).algebraMap_mem (D i j)))
  have a : ∀ i j, M i j + 2 * D i j = 0 := fun i j => by simpa using k i j 0
  have b : ∀ i j, M i j - 2 * D i j = 0 := fun i j => by
    have e := k i j (Real.pi / f)
    rw [mul_div_cancel₀ _ f0, Real.cos_pi] at e
    push_cast at e
    linear_combination e
  constructor <;> ext i j <;> rw [zero_apply]
  · linear_combination (a i j + b i j) / 2
  · linear_combination (a i j - b i j) / 4

#print axioms no_relation
#print axioms one_law
end Levelslaw
