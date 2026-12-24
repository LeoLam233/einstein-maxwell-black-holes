import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! C30R's mean-zero weak inverse, not a chartwise unconstrained
inverse. The Hilbert norm and gradient are to be supplied from
the same closed graph-space construction; Poincaré is the precise
input which eliminates the degenerate constant direction. -/
namespace EMClassification.Tod4
open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]

def closedGraphEnergyBilin (d : H →L[ℝ] J) (A : J →L[ℝ] J) :
    H →L[ℝ] H →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ H J ℝ).flip d).comp
    ((innerSL ℝ : J →L[ℝ] J →L[ℝ] ℝ).comp (A.comp d))

omit [CompleteSpace H] [CompleteSpace J] in theorem closedGraphEnergyBilin_apply
    (d : H →L[ℝ] J) (A : J →L[ℝ] J) (u v : H) :
    closedGraphEnergyBilin d A u v = inner ℝ (A (d u)) (d v) := by
  rfl

omit [CompleteSpace H] [CompleteSpace J] in theorem closedGraphEnergyBilin_coercive
    (d : H →L[ℝ] J) (A : J →L[ℝ] J) (C κ : ℝ) (hC : 0 < C) (hκ : 0 < κ)
    (hPoincare : ∀ u,‖u‖≤C*‖d u‖)
    (hElliptic : ∀ v,κ*‖v‖^2≤ inner ℝ (A v) v) :
    IsCoercive (closedGraphEnergyBilin d A) := by
  refine ⟨κ/C^2, by positivity, ?_⟩
  intro u
  rw [mul_assoc,←pow_two,closedGraphEnergyBilin_apply]
  have hSq : ‖u‖^2 ≤ C^2*‖d u‖^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hPoincare u) 2
  calc
    _ ≤ (κ/C^2)*(C^2*‖d u‖^2) := mul_le_mul_of_nonneg_left hSq (by positivity)
    _ = κ*‖d u‖^2 := by field_simp
    _ ≤ _ := hElliptic (d u)

omit [CompleteSpace J] in theorem stationaryGraph_meanZero_weak_inverse
    (d : H →L[ℝ] J) (A : J →L[ℝ] J) (C κ : ℝ) (hC : 0 < C) (hκ : 0 < κ)
    (hPoincare : ∀ u,‖u‖≤C*‖d u‖)
    (hElliptic : ∀ v,κ*‖v‖^2≤ inner ℝ (A v) v)
    (ℓ : H →L[ℝ] ℝ) :
    ∃! u : H, (∀ v : H, inner ℝ (A (d u)) (d v)=ℓ v) ∧ ‖u‖≤(C^2/κ)*‖ℓ‖ := by
  let B := closedGraphEnergyBilin d A
  let good := closedGraphEnergyBilin_coercive d A C κ hC hκ hPoincare hElliptic
  let Q := good.continuousLinearEquivOfBilin
  let f := (InnerProductSpace.toDual ℝ H).symm ℓ
  let u := Q.symm f
  have hInner (v : H) : inner ℝ f v = ℓ v := by
    change inner ℝ ((InnerProductSpace.toDual ℝ H).symm ℓ) v = ℓ v
    exact InnerProductSpace.toDual_symm_apply
  have hu (v : H) : B u v=ℓ v := by
    rw [←good.continuousLinearEquivOfBilin_apply]
    change inner ℝ (Q (Q.symm f)) v = ℓ v
    rw [Q.apply_symm_apply]
    exact hInner v
  have hBd : ‖u‖≤(C^2/κ)*‖ℓ‖ := by
    by_cases h0 : u=0
    · simpa only [h0,norm_zero] using (show 0 ≤ (C^2/κ)*‖ℓ‖ by positivity)
    have up : 0<‖u‖ := norm_pos_iff.mpr h0
    have cc : 0 < κ/C^2 := by positivity
    have hB : (κ/C^2)*‖u‖*‖u‖≤B u u := by
      have h1 : ‖u‖*‖u‖ ≤ C^2*‖d u‖^2 := by
        rw [←pow_two,←mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hPoincare u) 2
      calc
        _ = (κ/C^2)*(‖u‖*‖u‖) := by rw [mul_assoc]
        _ ≤ (κ/C^2)*(C^2*‖d u‖^2) := mul_le_mul_of_nonneg_left h1 cc.le
        _ = κ*‖d u‖^2 := by field_simp
        _ ≤ _ := hElliptic (d u)
    have hb : (κ/C^2)*‖u‖ ≤ ‖ℓ‖ := by
      apply (mul_le_mul_iff_left₀ up).mp
      rw [hu] at hB
      exact hB.trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm u))
    have hq : ‖u‖ ≤ (‖ℓ‖*C^2)/κ := by
      rw [div_mul_eq_mul_div] at hb
      apply (le_div_iff₀ hκ).mpr
      simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hC)).mp hb
    calc
      ‖u‖ ≤ (‖ℓ‖*C^2)/κ := hq
      _ = (C^2/κ)*‖ℓ‖ := by ring
  refine ⟨u,⟨fun v => (closedGraphEnergyBilin_apply d A u v).symm.trans (hu v),hBd⟩,?_⟩
  intro w hw
  have ee (v : H) : inner ℝ f v = B w v :=
    (hInner v).trans
      ((hw.1 v).symm.trans (closedGraphEnergyBilin_apply d A w v).symm)
  have hh := good.unique_continuousLinearEquivOfBilin ee
  exact Q.injective (hh.symm.trans (Q.apply_symm_apply f).symm)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.closedGraphEnergyBilin_apply
#print axioms EMClassification.Tod4.closedGraphEnergyBilin_coercive
#print axioms EMClassification.Tod4.stationaryGraph_meanZero_weak_inverse