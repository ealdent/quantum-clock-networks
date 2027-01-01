import Anylaw

/- **The packet in the equation of the most general kind.**

The packet of `Movingwave` with all its mixed slopes, put into the equation turned around (`Anylaw.turn`). **What is proved.** The result is the packet times what Hamilton's function says at the place and with the slope of the phase (`symbol`), a part with one power of `K⁻¹` (`trace`), a part with two, and what the cut adds (`turn_wave`). This is exact. -/
namespace Anywave
open MeasureTheory Set Topology Function Manyheavy Movingwave Anylaw

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The slope of the phase at the distance `x` from the middle. -/
noncomputable def pace (p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) (i : ι) : ℂ := p i + bend N x i

/-- **Hamilton's function** at the place `q` with the slopes `u`. -/
noncomputable def symbol (L : Law ι W) (q : ι → ℝ) (u : ι → ℂ) : ℂ := ∑ i, ∑ j, (L.metric q i j : ℂ) * u i * u j + 2 * ∑ i, (L.shift q i : ℂ) * u i + L.V q

/-- What the width of the packet and the order of the factors add, with one power of `K⁻¹`. -/
noncomputable def trace (L : Law ι W) (q : ι → ℝ) (u : ι → ℂ) (N : ι → ι → ℂ) : ℂ := ∑ i, ∑ j, (L.metric q i j : ℂ) * N i j + ∑ i, (L.first q i : ℂ) * u i + 2 * L.fade q

section
variable [DecidableEq ι]

/-- What stands behind the phase in the mixed second slope, apart from what the phase gives. -/
noncomputable def mix (K R : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) (i j : ι) : ℂ :=
  -(Complex.I * K * N i j) * (cut R (far x) : ℂ) + -(Complex.I * K * pace p N x i) * (cut₁ R (far x) * (2 * x j) : ℝ) + (cut₂ R (far x) * (2 * x j) * (2 * x i) + cut₁ R (far x) * (2 * along j i) : ℝ)
/-- The second slope of the packet in the directions `i` and `j`. -/
noncomputable def mixed (K R : ℝ) (c : ℂ) (A : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (i j : ι) (x : ι → ℝ) : ℂ :=
  c * (Complex.exp (-(Complex.I * K * phase A p N x)) * (-(Complex.I * K * pace p N x j) * side K R p N x i + mix K R p N x i j))

theorem bend_mixed (N : ι → ι → ℂ) (q z : ι → ℝ) (i j : ι) : HasDerivAt (fun t : ℝ => bend N (q + t • along j - z) i) (N i j) 0 := by
  have := bend_moves (N := fun _ => N) (N' := fun _ _ => 0) (t := 0) (fun i j => hasDerivAt_const _ _) (fun k => step q z j k) i
  refine this.congr_deriv ?_
  have a : bend N (along j) i = N i j := by
    rw [bend, ← only (fun k => N i k) j]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [a]
  simp [bend]

/-- **The mixed second slopes of the packet.** -/
theorem wave₁_mixed (K R : ℝ) (c : ℂ) {A : ℝ} {p : ι → ℝ} {N : ι → ι → ℂ} (even : ∀ i j, N i j = N j i) (z : ι → ℝ) (i j : ι) :
    Slope (along j) (fun q => wave₁ K R c A p N i (q - z)) fun q => mixed K R c A p N i j (q - z) := fun q => by
  have f := far_side q z j
  have a := (cut_moves R (far (q + (0 : ℝ) • along j - z))).comp (0 : ℝ) f
  have a₁ := (cut₁_moves R (far (q + (0 : ℝ) • along j - z))).comp (0 : ℝ) f
  have x : HasDerivAt (fun t : ℝ => 2 * (q + t • along j - z) i) (2 * along j i) 0 := (step q z j i).const_mul 2
  have s := ((((bend_mixed N q z i j).const_add (p i : ℂ)).const_mul (Complex.I * K)).neg.mul a.ofReal_comp).add (a₁.mul x).ofReal_comp
  have b := (exp_moves (K := K) (phase_side (A := A) (p := p) even q z j) s).const_mul c
  refine b.congr_deriv ?_
  simp only [zero_smul, add_zero, comp_apply, mixed, side, mix, pace, Pi.mul_apply, Pi.neg_apply, Pi.add_apply]

/-- What the slopes of the cut add, for the power `κ = K⁻¹`. -/
noncomputable def brim (L : Law ι W) (κ R : ℝ) (q p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) : ℂ :=
  -(2 * Complex.I) * (cut₁ R (far x) : ℂ) * ∑ i, ∑ j, (L.metric q i j : ℂ) * (pace p N x i * x j + pace p N x j * x i) - 4 * Complex.I * (cut₁ R (far x) : ℂ) * ∑ i, (L.shift q i : ℂ) * x i
    + κ * (∑ i, ∑ j, (L.metric q i j : ℂ) * (4 * (cut₂ R (far x) : ℂ) * x i * x j + 2 * (cut₁ R (far x) : ℂ) * (along j i : ℝ)) + 2 * (cut₁ R (far x) : ℂ) * ∑ i, (L.first q i : ℂ) * x i)

/-- **The packet in the equation turned around.** -/
theorem turn_wave (L : Law ι W) {K : ℝ} (K0 : K ≠ 0) (R : ℝ) (c : ℂ) (A : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (z q : ι → ℝ) :
    turn L K (fun q => wave K R c A p N (q - z)) (fun i q => wave₁ K R c A p N i (q - z)) (fun i j q => mixed K R c A p N i j (q - z)) q
      = wave K R c A p N (q - z) * (-symbol L q (pace p N (q - z)) - Complex.I * (K : ℂ)⁻¹ * trace L q (pace p N (q - z)) N + (K : ℂ)⁻¹ ^ 2 * L.tail q)
        + c * (Complex.exp (-(Complex.I * K * phase A p N (q - z))) * ((K : ℂ)⁻¹ * brim L K⁻¹ R q p N (q - z))) := by
  have K1 : (K : ℂ) ≠ 0 := by exact_mod_cast K0
  obtain ⟨x, hx⟩ : ∃ x, x = q - z := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp (-(Complex.I * K * phase A p N x)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ι → ℂ, u = pace p N x := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = (cut R (far x) : ℂ) := ⟨_, rfl⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℂ, β₁ = (cut₁ R (far x) : ℂ) := ⟨_, rfl⟩
  obtain ⟨β₂, hβ₂⟩ : ∃ β₂ : ℂ, β₂ = (cut₂ R (far x) : ℂ) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = (K : ℂ)⁻¹ := ⟨_, rfl⟩
  have Kκ : (K : ℂ) * κ = 1 := by rw [hκ, mul_inv_cancel₀ K1]
  have hκ' : ((K⁻¹ : ℝ) : ℂ) = κ := by rw [hκ, Complex.ofReal_inv]
  have w₁ : ∀ i, wave₁ K R c A p N i x = c * E * (-(Complex.I * K * u i) * β + 2 * β₁ * x i) := fun i => by
    rw [wave₁, side, ← hE, hβ, hu, pace]
    push_cast
    rw [← hβ₁]
    ring
  have w₂ : ∀ i j, mixed K R c A p N i j x = c * E * ((-(K : ℂ) ^ 2 * (u i * u j) - Complex.I * K * N i j) * β - 2 * Complex.I * K * β₁ * (u i * x j + u j * x i) + (4 * β₂ * x i * x j + 2 * β₁ * (along j i : ℝ))) := fun i j => by
    rw [mixed, side, mix, ← hE, ← hu]
    have : (p i : ℂ) + bend N x i = u i := by rw [hu, pace]
    rw [this]
    push_cast
    rw [← hβ₁, ← hβ₂, ← hβ]
    linear_combination (c * E * (K : ℂ) ^ 2 * (u i * u j) * β) * Complex.I_sq
  rw [turn, ← hx]
  simp only [w₁, w₂]
  rw [wave, symbol, trace, brim, ← hE, ← hu, ← hβ, ← hβ₁, ← hβ₂, ← hκ, hκ']
  have s₂ : ∑ i, ∑ j, (L.metric q i j : ℂ) * (c * E * ((-(K : ℂ) ^ 2 * (u i * u j) - Complex.I * K * N i j) * β - 2 * Complex.I * K * β₁ * (u i * x j + u j * x i) + (4 * β₂ * x i * x j + 2 * β₁ * (along j i : ℝ))))
      = c * E * (-(K : ℂ) ^ 2 * β * ∑ i, ∑ j, (L.metric q i j : ℂ) * u i * u j - Complex.I * K * β * ∑ i, ∑ j, (L.metric q i j : ℂ) * N i j - 2 * Complex.I * K * β₁ * ∑ i, ∑ j, (L.metric q i j : ℂ) * (u i * x j + u j * x i)
        + ∑ i, ∑ j, (L.metric q i j : ℂ) * (4 * β₂ * x i * x j + 2 * β₁ * (along j i : ℝ))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have s₁ : ∀ a : ι → ℝ, ∑ i, (a i : ℂ) * (c * E * (-(Complex.I * K * u i) * β + 2 * β₁ * x i)) = c * E * (-(Complex.I * K * β) * ∑ i, (a i : ℂ) * u i + 2 * β₁ * ∑ i, (a i : ℂ) * x i) := fun a => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [s₂, s₁, s₁]
  obtain ⟨S1, h1⟩ : ∃ z, z = ∑ i, ∑ j, (L.metric q i j : ℂ) * u i * u j := ⟨_, rfl⟩
  obtain ⟨S2, h2⟩ : ∃ z, z = ∑ i, ∑ j, (L.metric q i j : ℂ) * N i j := ⟨_, rfl⟩
  obtain ⟨S3, h3⟩ : ∃ z, z = ∑ i, ∑ j, (L.metric q i j : ℂ) * (u i * x j + u j * x i) := ⟨_, rfl⟩
  obtain ⟨S4, h4⟩ : ∃ z, z = ∑ i, ∑ j, (L.metric q i j : ℂ) * (4 * β₂ * x i * x j + 2 * β₁ * (along j i : ℝ)) := ⟨_, rfl⟩
  obtain ⟨S5, h5⟩ : ∃ z, z = ∑ i, (L.first q i : ℂ) * u i := ⟨_, rfl⟩
  obtain ⟨S6, h6⟩ : ∃ z, z = ∑ i, (L.first q i : ℂ) * x i := ⟨_, rfl⟩
  obtain ⟨S7, h7⟩ : ∃ z, z = ∑ i, (L.shift q i : ℂ) * u i := ⟨_, rfl⟩
  obtain ⟨S8, h8⟩ : ∃ z, z = ∑ i, (L.shift q i : ℂ) * x i := ⟨_, rfl⟩
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]
  linear_combination (c * E * (-(β * S1) * (K * κ + 1) - Complex.I * κ * β * S2 - 2 * Complex.I * κ * β₁ * S3 - Complex.I * κ * β * S5)) * Kκ + (c * E * 2 * β * S7 * (K * κ)) * Complex.I_sq - (c * E * 2 * β * S7) * Kκ
end

#print axioms bend_mixed
#print axioms wave₁_mixed
#print axioms turn_wave
end Anywave
