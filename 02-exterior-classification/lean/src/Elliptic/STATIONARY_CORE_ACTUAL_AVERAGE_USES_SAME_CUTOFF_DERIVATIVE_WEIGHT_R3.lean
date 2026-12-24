import TOD4_STATIONARY_CORE_ACTUAL_UNIT_AVERAGE_TESTS_TRUE_FUTURE_VECTORS_R2

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
namespace EMClassification.Tod4
noncomputable section

/-- The coefficient in the genuine compact averaging integrand
is exactly the derivative of the actual cutoff evaluated at the
same transported potential. The physical family of unweighted
differentials is not reselected. -/
theorem actualStationary_same_average_cutoff_left_jet
    (V : SpaceTimeModel×ℝ→ℝ) (η : ℝ→ℝ) (x : SpaceTimeModel) (t : ℝ)
    (vS : ContDiffAt ℝ ∞ V (x,t)) (ηS : ContDiffAt ℝ ∞ η (V (x,t))) :
    gncActualParametricLeftFDeriv (η∘V) (x,t)=
      deriv η (V (x,t)) • gncActualParametricLeftFDeriv V (x,t) := by
  have L := gnc_actual_joint_smooth_left_slice_hasFDerivAt V x t vS
  have E := ((ηS.differentiableAt (by simp)).hasDerivAt).comp_hasFDerivAt x L
  have D := gnc_actual_joint_smooth_left_slice_hasFDerivAt (η∘V) x t
    (ηS.comp (x,t) vS)
  have H : HasFDerivAt (fun y=>η (V (y,t)))
      (deriv η (V (x,t)) • gncActualParametricLeftFDeriv V (x,t)) x := E
  exact D.unique H

/-- Positivity of the actual affine average is recovered from
the original transported local time and the true unit-generator
receipt, after inserting the actual cutoff with no free weight. -/
theorem actualStationary_same_average_temporal_from_actual_cutoff_and_tube
    (V : SpaceTimeModel×ℝ→ℝ) (η : ℝ→ℝ) (U : Set SpaceTimeModel) (O : IsOpen U)
    (x T : SpaceTimeModel) (X : x∈U)
    (vS : ∀ y∈U,∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ V (y,t))
    (ηS : ContDiff ℝ ∞ η)
    (η0 : ∀ t∈Icc (0:ℝ) 1,0≤deriv η (V (x,t))) :
    let f := fun y : SpaceTimeModel=>∫ t in (0:ℝ)..1,η (V (y,t))
    (fderiv ℝ f x) T=1→
    ∀ v : SpaceTimeModel,(∀ t∈Icc (0:ℝ) 1,0<gncActualParametricLeftFDeriv V (x,t) v)→
      0<(fderiv ℝ f x) v := by
  intro f G v vg
  let K := η∘V
  let w := fun t=>deriv η (V (x,t))
  let L := fun t=>gncActualParametricLeftFDeriv V (x,t)
  have KS (y : SpaceTimeModel) (Y : y∈U) (t : ℝ) (T : t∈Icc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ K (y,t) := ηS.contDiffAt.comp _ (vS y Y t T)
  have LS : ContinuousOn L (Icc (0:ℝ) 1) :=
    gnc_actual_joint_smooth_parameter_slice_continuousOn (gncActualParametricLeftFDeriv V) x
      (fun t T=>gnc_actual_joint_smooth_left_FDeriv V _ (vS x X t T))
  have Dη : Continuous (deriv η) := by
    change Continuous (fun z=>fderiv ℝ η z 1)
    exact (ηS.continuous_fderiv (by simp)).clm_apply continuous_const
  have VS : ContinuousOn (fun t=>V (x,t)) (Icc (0:ℝ) 1) :=
    gnc_actual_joint_smooth_parameter_slice_continuousOn V x (vS x X)
  have WS : ContinuousOn w (Icc (0:ℝ) 1) := Dη.comp_continuousOn VS
  have H (t : ℝ) (T : t∈Icc (0:ℝ) 1) : gncActualParametricLeftFDeriv K (x,t)=w t • L t :=
    actualStationary_same_average_cutoff_left_jet V η x t (vS x X t T) ηS.contDiffAt
  exact actualStationary_same_compact_true_average_positive_on_every_tested_vector
    K U O x T X KS w L WS LS η0 H G v vg

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualStationary_same_average_cutoff_left_jet
#print axioms EMClassification.Tod4.actualStationary_same_average_temporal_from_actual_cutoff_and_tube