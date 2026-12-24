import DOC_ACTUAL_CHART_CENTER_TENSOR_R3
import CHRONOLOGY_FIXED_CONE_GEOMETRY_R4

open Set Filter Function
open scoped BigOperators
namespace EMClassification
noncomputable section

def killingTailFlatPair (u v : SpaceTimeModel) : ℝ :=
  -(u 0*v 0) + ∑ i : Fin 3, u i.succ*v i.succ

def killingTailWeakFuture (u : SpaceTimeModel) : Prop :=
  0 ≤ u 0 ∧ killingTailFlatPair u u ≤ 0

theorem killingTail_opposite_future_zero {u : SpaceTimeModel}
    (hu : killingTailWeakFuture u) (hn : killingTailWeakFuture (-u)) : u = 0 := by
  have hz : u 0 = 0 := le_antisymm (by simpa only [PiLp.neg_apply,neg_nonneg] using hn.1) hu.1
  have hS : (∑ i : Fin 3, u i.succ*u i.succ) ≤ 0 := by
    simpa only [killingTailFlatPair,hz,mul_zero,neg_zero,zero_add] using hu.2
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hz
  · have hle := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => mul_self_nonneg (u l.succ))
      (Finset.mem_univ j)
    change u j.succ = 0
    exact mul_self_eq_zero.mp (le_antisymm (hle.trans hS) (mul_self_nonneg _))

/-- A Lorentz-skew limit which kills all spatial axes is identically
zero; evaluation on the time axis is forced by skewness in the same
fixed orthonormal frame. -/
theorem killingTail_skew_spatial_zero (L : SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (hSkew : ∀ v w, killingTailFlatPair (L v) w + killingTailFlatPair v (L w) = 0)
    (hSpace : ∀ i : Fin 3, L (eAxis i.succ) = 0) : L = 0 := by
  have he (a b : Fin 4) : eAxis a b = if b=a then 1 else 0 := rfl
  have hTime : L (eAxis 0) = 0 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := hSkew (eAxis 0) (eAxis 0)
      simp only [killingTailFlatPair,he,Fin.succ_ne_zero,ite_false,ite_true,mul_zero,zero_mul,
        mul_one,one_mul,Finset.sum_const_zero,add_zero] at h
      change L (eAxis 0) 0 = 0
      linarith
    · have h := hSkew (eAxis 0) (eAxis j.succ)
      rw [hSpace j] at h
      have hz : (0 : Fin 4) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      change L (eAxis 0) j.succ = 0
      simpa [killingTailFlatPair,he,hz] using h
  have hL : L.toLinearMap = 0 := by
    apply (EuclideanSpace.basisFun Ix4 ℝ).toBasis.ext
    intro j
    change L ((EuclideanSpace.basisFun Ix4 ℝ) j) = 0
    rw [← eAxis_eq_orthonormalBasis]
    exact Fin.cases hTime hSpace j
  exact ContinuousLinearMap.ext (fun v => congrArg (fun F : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel => F v) hL)

end
end EMClassification
#print axioms EMClassification.killingTail_opposite_future_zero
#print axioms EMClassification.killingTail_skew_spatial_zero
