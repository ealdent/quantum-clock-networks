import Direction.Matrices

-- ClockExchangeReadKeys.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def spot (i j : Z) : ℂ := if i=j then Complex.I else 1
def color (i : Z) := tag (spot i)

omit [Fintype Z] in
theorem unit_spot (i : Z) : UnitPhases (spot i) := by
  intro j;unfold spot;split_ifs <;> simp

omit [Fintype Z] in
theorem distinguish {x y : Z × Z} (a : x ≠ y) (b : y ≠ x.swap) :
    ∃ i, color i y ≠ color i x := by
  by_contra! g
  obtain ⟨u,v⟩ := x
  obtain ⟨w,z⟩ := y
  have d : ∀ i, spot i u * spot i v = spot i w * spot i z := fun i => (g i).symm
  have k : ∀ i j : Z, spot i j ≠ 0 := by
    intro i j;unfold spot;split_ifs <;> simp
  have h : Complex.I ≠ 1 := by
    intro z
    have m := congrArg Complex.im z
    norm_num at m
  by_cases c : u=w
  · subst w
    have l : v ≠ z := fun r => a (by rw [r])
    exact h (by simpa [spot,l] using mul_left_cancel₀ (k v u) (d v))
  by_cases e : u=z
  · subst z
    have l : v ≠ w := fun r => b (by rw [r];rfl)
    have p := d v;rw [mul_comm _ (spot v u)] at p
    exact h (by simpa [spot,l] using mul_left_cancel₀ (k v u) p)
  by_cases l : u=v
  · have m : (-1:ℂ) = 1 := by simpa [spot,c,e,l.symm] using d u
    norm_num at m
  exact h (by simpa [spot,c,e,l] using d u)

end ClockNetwork.ExchangeRead
end

-- ClockBinarySignMatrix.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinarySign
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir BinaryStates Selection
open scoped ComplexConjugate
variable {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq J]
variable {A T U : Operator Z} {D : Mat Z} {a : ℝ} {v : Z → ℂ}

def mat (T : Operator Z) := LinearMap.toMatrix' T
def op (D : Mat Z) := Matrix.toLin' D

theorem matrix (D : Mat Z) : mat (op D) = D := LinearMap.toMatrix'_toLin' D
theorem recover (T : Operator Z) : op (mat T) = T := Matrix.toLin'_toMatrix' T

theorem symmetric (h : D.IsHermitian) : SymmetricOp (op D) := by
  intro u v
  change star u ⬝ᵥ D.mulVec v = star (D.mulVec u) ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec,Matrix.star_mulVec,h.eq]

theorem norm_one (B : Reservoir.Basis A J) (j : J) : weight (B.vec j) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,B.orth,if_pos rfl,Complex.ofReal_one]

theorem spectral (B : Reservoir.Basis A J) :
    mat A = ∑ j, B.energy j • ray (B.vec j) := by
  ext x y
  have e := Reservoir.decode B (A (Meter.ket y))
  have k : (fun z => if z = y then (1:ℂ) else 0) = Meter.ket y := by
    funext z
    simp [Meter.ket,eq_comm]
  rw [mat,LinearMap.toMatrix'_apply,k,← congrFun e x]
  change expand _ _ x = _
  simp only [expand,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,ray,
    Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,diagonalize]
  refine sum_congr rfl fun i _ => ?_
  have q : Reservoir.component B (Meter.ket y) i = conj (B.vec i y) := by
    simp [Reservoir.component,Family.coefficients,dot,Meter.ket]
  rw [q];ring

theorem signed_mean (B : Reservoir.Basis A J) (T : Operator Z) :
    probability T (mat A) = ∑ j, B.energy j * mean T (B.vec j) := by
  rw [spectral B]
  simp only [probability,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    ray_prob,Complex.real_smul,Complex.re_sum,Complex.re_ofReal_mul,mean]

end ClockNetwork.BinarySign
end

-- ClockBinarySignTest.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinarySign
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir BinaryStates Selection
open scoped ComplexConjugate
variable {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq J]
variable {A T U : Operator Z} {D : Mat Z} {a : ℝ} {v : Z → ℂ}

def value (a : ℝ) := if 0 < a then (1:ℝ) else if a < 0 then 0 else 1/2

theorem interval (a : ℝ) : 0 ≤ value a ∧ value a ≤ 1 := by
  unfold value;split_ifs <;> norm_num

variable (B : Reservoir.Basis A J)

def test : Operator Z where
  toFun u := synth B (fun j => (value (B.energy j):ℂ) * component B u j)
  map_add' u v := by
    rw [← map_add]
    apply congrArg (synth B)
    funext j
    simp [Reservoir.component,Family.coefficients,dot_add_r,mul_add]
  map_smul' c u := by
    rw [← map_smul]
    apply congrArg (synth B)
    funext j
    simp [Reservoir.component,Family.coefficients,dot_scale_r,mul_left_comm]

theorem coord (v : Z → ℂ) (j : J) :
    component B (test B v) j = (value (B.energy j):ℂ) * component B v j :=
  B.toFamily.component _ j

theorem statistics (v : Z → ℂ) :
    mean (test B) v = ∑ j, value (B.energy j) * Complex.normSq (component B v j) := by
  rw [mean,← parseval B,dot,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coord,mul_left_comm,← Complex.normSq_eq_conj_mul_self,Complex.re_ofReal_mul,
    Complex.ofReal_re]

theorem effect : Effect (test B) := by
  constructor
  · intro u v
    rw [← parseval B,← parseval B (test B u),dot,dot]
    refine sum_congr rfl fun j _ => ?_
    rw [coord,coord,map_mul,Complex.conj_ofReal];ring
  · intro u
    rw [statistics]
    exact sum_nonneg fun _ _ =>
      mul_nonneg (interval _).1 (Complex.normSq_nonneg _)
  intro u
  have r := norm_synth B (component B u)
  rw [Reservoir.decode] at r
  rw [statistics,r,weight]
  exact sum_le_sum fun _ _ => mul_le_of_le_one_left (Complex.normSq_nonneg _) (interval _).2

theorem acts (g : Eigen A a v) : test B v = (value a:ℂ) • v := by
  apply Grouped.coeff_eq B
  intro j
  have p := diagonalize B v j
  rw [show A v = _ from g,
    show component B ((a:ℂ) • v) j = (a:ℂ) * component B v j from dot_scale_r ..] at p
  rw [coord,show component B ((value a:ℂ) • v) j = (value a:ℂ) * component B v j from dot_scale_r ..]
  by_cases e : component B v j = 0
  · rw [e,mul_zero,mul_zero]
  have q := Complex.ofReal_injective (mul_right_cancel₀ e p)
  rw [q]

end ClockNetwork.BinarySign
end

-- ClockBinarySignMaximum.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinarySign
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir BinaryStates Selection
open scoped ComplexConjugate
variable {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq J]
variable {A T U : Operator Z} {D : Mat Z} {a : ℝ} {v : Z → ℂ}

variable (B : Reservoir.Basis A J)

def gain := ∑ j, max (B.energy j) 0

theorem upper (h : Effect T) : probability T (mat A) ≤ gain B := by
  rw [signed_mean B]
  refine sum_le_sum fun j _ => ?_
  rcases le_total (B.energy j) 0 with g|g
  · exact (mul_nonpos_of_nonpos_of_nonneg g (h.lower _)).trans (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  exact mul_le_of_le_one_right g ((h.upper _).trans_eq (norm_one B j))

theorem attains : probability (test B) (mat A) = gain B := by
  rw [signed_mean B]
  apply sum_congr rfl
  intro j _
  rw [mean,acts B (B.eigen j),dot_scale_r,dot_self,norm_one B,
    Complex.ofReal_one,mul_one,Complex.ofReal_re]
  unfold value
  split_ifs with p q
  · rw [mul_one,max_eq_left p.le]
  · rw [mul_zero,max_eq_right q.le]
  rw [show B.energy j = 0 from by linarith,zero_mul,max_self]

def choice (h : D.IsHermitian) := test (energyBasis (symmetric h))
def positive (h : D.IsHermitian) := gain (energyBasis (symmetric h))

theorem optimal (h : D.IsHermitian) :
    Effect (choice h) ∧ probability (choice h) D = positive h ∧
    ∀ T, Effect T → probability T D ≤ positive h := by
  let Q := energyBasis (symmetric h)
  exact ⟨effect Q,by simpa only [matrix] using attains Q,
    fun _ e => by simpa only [matrix] using upper Q e⟩

end ClockNetwork.BinarySign
end

-- ClockBinarySignEquivariance.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinarySign
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir BinaryStates Selection
open scoped ComplexConjugate
variable {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq J]
variable {A T U : Operator Z} {D : Mat Z} {a : ℝ} {v : Z → ℂ}

variable (B : Reservoir.Basis A J)

theorem ext (h : ∀ j, T (B.vec j) = U (B.vec j)) : T = U := by
  apply LinearMap.ext
  intro v
  have p := B.full v
  rw [expand_eq] at p
  rw [← p,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,h i]

theorem preserves (g : U * A = A * U) : U * test B = test B * U := by
  apply ext B
  intro j
  have p : Eigen A (B.energy j) (U (B.vec j)) := by
    change (A * U) _ = _
    rw [← g,Module.End.mul_apply,show A (B.vec j) = _ from B.eigen j,map_smul]
  rw [Module.End.mul_apply,Module.End.mul_apply,acts B p,acts B (B.eigen j),map_smul]

theorem commutes (h : D.IsHermitian) (g : U * op D = op D * U) :
    U * choice h = choice h * U := preserves (energyBasis (symmetric h)) g

theorem commutes_matrix (h : D.IsHermitian) {L : Mat Z} (g : Commute L D) :
    Commute L (mat (choice h)) := by
  have e : op L * op D = op D * op L := by
    apply LinearMap.ext
    intro v
    change Matrix.toLin' L (Matrix.toLin' D v) = Matrix.toLin' D (Matrix.toLin' L v)
    rw [← Matrix.toLin'_mul_apply,g.eq,Matrix.toLin'_mul_apply]
  change _ * _ = _ * _
  have r := congrArg mat (commutes h e)
  unfold mat op at *
  rwa [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul,LinearMap.toMatrix'_toLin'] at r

end ClockNetwork.BinarySign
end

-- ClockEpochPinch.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open BinarySign ExchangeRead EnergyShell BinaryStates Selection Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def law (F : Z → ℝ) := Matrix.diagonal fun i => (F i:ℂ)

theorem diagonal_law (h : ExchangeRead.Stationary F ρ) : Commute (law F) ρ := by
  change _ * _ = _ * _
  ext i j
  rw [law,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases g : ρ i j = 0
  · rw [g,mul_zero,zero_mul]
  rw [h _ _ g,mul_comm]

theorem stationary (h : Commute (law F) ρ) : ExchangeRead.Stationary F ρ := by
  intro i j g
  have e := congrArg (fun M : Mat Z => M i j) h.eq
  dsimp only [law] at e
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (ρ i j)] at e
  exact Complex.ofReal_injective (mul_right_cancel₀ g e)

end ClockNetwork.Epoch
end

-- ClockEpochSwap.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open BinarySign ExchangeRead EnergyShell BinaryStates Selection Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

variable {v : Mat (Z × Z)}

theorem other (h : State ρ) (T : Operator Z) :
    BinaryStates.probability (1-T) ρ = 1 - BinaryStates.probability T ρ := by
  simp only [BinaryStates.probability,map_sub,LinearMap.toMatrix'_one,sub_mul,one_mul,
    Matrix.trace_sub,h.normalized,Complex.sub_re,Complex.one_re]

end ClockNetwork.Epoch
end

-- ClockFrozenRestriction.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Frozen
open Readout Resonance Register Offset Apparatus Grouped

open Epoch BinarySign ExchangeRead EnergyShell BinaryStates Selection Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}
open scoped ComplexOrder
variable {T : Operator Z} {D : Z → Prop} {v : Mat (Z × Z)}

theorem interval (h : ρ.PosSemidef) (a : Effect T) :
    BinaryStates.probability T ρ ∈ Set.Icc (0:ℝ) ρ.trace.re := by
  obtain ⟨w,rfl⟩ := ProgramPacking.rays h
  simp only [MixedReference.sum_prob,Matrix.trace_sum,prob_ray,trace_ray,Complex.re_sum,
    Complex.ofReal_re]
  exact ⟨sum_nonneg fun _ _ => a.lower _,sum_le_sum fun _ _ => a.upper _⟩

end ClockNetwork.Frozen
end

-- ClockAbstainDevice.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Real

open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

theorem complement (g : Effect T) : Effect (1-T) := by
  have e (u : Z → ℂ) : mean (1-T) u = weight u - mean T u := by
    rw [mean,LinearMap.sub_apply,Module.End.one_apply,dot_sub_r,dot_self,Complex.sub_re,
      Complex.ofReal_re,mean]
  refine ⟨?_,fun u => by rw [e];exact sub_nonneg.mpr (g.upper _),
    fun u => by rw [e];exact sub_le_self _ (g.lower _)⟩
  intro u v
  simp only [LinearMap.sub_apply,Module.End.one_apply,dot_sub_r,dot_sub_l,g.herm u v]

end ClockNetwork.Abstain
end

-- ClockAbstainEntries.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Real

open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

theorem cell (T : Operator Z) (i j : Z) : mat T i j = dot (Meter.ket i) (T (Meter.ket j)) := by
  rw [mat,LinearMap.toMatrix'_apply]
  have c : (fun z => if z = j then (1:ℂ) else 0) = Meter.ket j := by
    funext z;simp [Meter.ket,eq_comm]
  rw [c]
  simp [dot,Meter.ket]

theorem herm (g : Effect T) (i j : Z) : mat T j i = conj (mat T i j) := by
  rw [cell,cell,dual,g.herm]

end ClockNetwork.Abstain
end

-- ClockBandClockRoot.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection
open ToneRead (spin)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}

def tick (d : ℕ) := 2 * Real.pi / d
def root (d : ℕ) := spin (tick d)
def node (i : Fin d) := root d ^ i.val

theorem primitive (b : 0 < d) : IsPrimitiveRoot (root d) d := by
  have e : root d = Complex.exp (2 * (Real.pi:ℂ) * Complex.I / d) := by
    simp only [root,tick,spin,rotation,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast,mul_one]
    congr 1;ring
  rw [e]
  exact Complex.isPrimitiveRoot_exp d b.ne'

theorem injective : Function.Injective (node (d:=d)) := by
  intro i j h
  exact Fin.ext ((primitive (Nat.zero_lt_of_lt i.isLt)).pow_inj i.isLt j.isLt h)

theorem unit (i : Fin d) : ‖node i‖ = 1 := by
  rw [node,root,norm_pow,ToneRead.unit,one_pow]

end ClockNetwork.BandClock
end

-- ClockDateRiskSupports.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateRisk
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}

variable {f g : ℝ → ℝ} {x y η : ℝ} {R K : Mat Z}

theorem form (a : A.IsHermitian) : (A*A).PosSemidef := by
  simpa only [a.eq] using Matrix.posSemidef_conjTranspose_mul_self A

end ClockNetwork.DateRisk
end

-- ClockDateEdgesLevel.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateEdges
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}

variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}

def level (z : Z) : Mat Z := Matrix.diagonal fun i => if i = z then 1 else 0

theorem fixed (z : Z) : level z * level z = level z := by
  ext i j
  rw [level,Matrix.diagonal_mul]
  split <;> simp_all [Matrix.diagonal_apply]
  rintro rfl
  assumption

theorem state_level (z : Z) : State (level z) := by
  have e : (level z).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    simp [level,Matrix.diagonal_apply,eq_comm]
    split_ifs <;> simp_all
  refine ⟨(by simpa only [fixed] using DateRisk.form e),?_⟩
  simp [level,Matrix.trace_diagonal]

end ClockNetwork.DateEdges
end
