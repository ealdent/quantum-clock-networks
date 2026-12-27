import Frontiers.clock_record_time.extensions.Embed

/-! One fixed physical instrument attains the bound for every unit
vector in an arbitrary sector with the calibrated clock marginal. -/
namespace BinaryRecord
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {M : Type*} [Fintype M] {P : Submodule ℂ (Space M)}

theorem codespace {V : Pair M} (iso : Vᴴ * V = 1) (K : Bit) :
    (V*K)ᴴ * (V*K) = Kᴴ * K := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
    iso, Matrix.one_mul]

theorem bit_reduction {V : Pair M} (iso : Vᴴ * V = 1) {K J : Bit}
    (channel : Channel K J) :
    Channel (V*K) (V*J) ∧ error (V*K) (V*J) = error K J := by
  simp only [error, prob, Channel, codespace iso]
  exact ⟨channel, trivial⟩

theorem attain {V : Pair M} (hp : Calibrated P)
    (iso : Vᴴ * V = 1) (mem : pack (V*C) ∈ P) {K J : Bit}
    (channel : Channel K J) {e : ℝ} (err : error K J = e)
    (value : 1 - (‖(K*G).trace‖^2 + ‖(J*G).trace‖^2) = loss e) :
    error (V*K) (V*J) = e ∧ 1 - (acceptance P (V*K) + acceptance P (V*J)) = loss e := by
  obtain ⟨chan,g⟩ := bit_reduction iso channel
  have actual := g.trans err
  refine ⟨actual, le_antisymm ?_ ?_⟩
  · rw [← value]
    exact sub_le_sub_left (add_le_add (achievable_amplitude iso mem K)
      (achievable_amplitude iso mem J)) _
  · rw [← actual]
    exact departure hp iso chan

variable [DecidableEq M]

set_option maxHeartbeats 1200000 in
theorem realize (hp : Calibrated P) {K J : Bit} (channel : Channel K J) :
    ∃ S T : Matrix M M ℂ, Sᴴ * S + Tᴴ * T = 1 ∧
      ∀ x : P, S * columns P x = columns P x * K ∧ T * columns P x = columns P x * J := by
  letI : InnerProductSpace ℂ (Space M) := inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (M × Fin 4)))
  let b := stdOrthonormalBasis ℂ P
  have h : ∀ x, ‖x‖ = 1 → (columns P x)ᴴ * columns P x = 1 :=
    fun x hx => (coordinates hp x hx).1
  refine ⟨_,_,extend (isometry (columns P) h b) channel, fun x => ?_⟩
  refine ⟨?_, action _ h b _ x⟩
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, support _ h, sub_self, add_zero, action _ h]

/-- Exact all-input tradeoff. The choice S,T precedes the universally
quantified input. Error e is conditional on labels 0 and 1 with equal
priors. The loss is unconditional across the four labels. -/
theorem sharp (hp : Calibrated P) {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1) :
    ∃ S T : Matrix M M ℂ, Sᴴ * S + Tᴴ * T = 1 ∧
      ∀ x : P, ‖x‖ = 1 →
        error (S * columns P x) (T * columns P x) = e ∧
        1 - (acceptance P (S * columns P x) + acceptance P (T * columns P x)) =
          (7:ℝ)/16 * (1 - 2 * Real.sqrt (e*(1-e))) := by
  obtain ⟨K,J,c,err,val⟩ := exact_bit he
  obtain ⟨S,T,complete,act⟩ := realize hp c
  refine ⟨S,T,complete, fun x hx => ?_⟩
  rw [(act x).1,(act x).2]
  obtain ⟨iso,v⟩ := coordinates hp x hx
  exact attain hp iso (by rw [v]; exact x.property) c err val

theorem lower (hp : Calibrated P) {S T : Matrix M M ℂ} (complete : Sᴴ*S + Tᴴ*T = 1)
    (x : P) (hx : ‖x‖ = 1) :
    loss (error (S * columns P x) (T * columns P x)) ≤
      1 - (acceptance P (S * columns P x) + acceptance P (T * columns P x)) :=
  physical (coordinates hp x hx).1 hp (coordinates hp x hx).1 complete

theorem seven_sixteenths (hp : Calibrated P)
    {S T : Matrix M M ℂ} (complete : Sᴴ*S + Tᴴ*T = 1)
    (x : P) (hx : ‖x‖ = 1) (exact_report : error (S * columns P x) (T * columns P x) = 0) :
    (7:ℝ)/16 ≤ 1 - (acceptance P (S * columns P x) + acceptance P (T * columns P x)) := by
  simpa [loss, exact_report] using lower hp complete x hx

end
end BinaryRecord
