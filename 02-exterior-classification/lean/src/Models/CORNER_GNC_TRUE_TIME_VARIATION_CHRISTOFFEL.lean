import TOD2_CORNER_GNC_ACTUAL_INVERSE_AND_CHRISTOFFEL_R3
import TOD2_REALIZATION_KN_PHYSICAL_SCALING_ACTUAL_CONNECTION_R2
import integration_tod3.StationaryActualCoordinateJets

/-! C30R L2111–2115: actual ∂vΓᵛᵢⱼ = −½∂r Pᵢⱼ, with
P=∂v g on the same written metric, paid by the genuine C² Hessian
symmetry. No coordinate differentiation is substituted. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.ChartCovariance
open EMClassification.KNConverse
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem gnc_original_time_derivative_of_upper_time_Christoffel
    (a0 b0 c0 h11 h12 h22:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (i j:GIx)
    (nondegenerate:∀ᶠ z in 𝓝 x,gncScreenDet (h11 z) (h12 z) (h22 z)≠0)
    (gSmooth:ContDiffAt ℝ 2 (fun z=>gncWrittenMetric a0 b0 c0 h11 h12 h22 z i j) x) :
    let g := gncWrittenMetric a0 b0 c0 h11 h12 h22
    chartPartial (fun y=>christoffel g y 0 i j) x 0=
      (-1/2)*chartPartial (fun y=>chartPartial (fun z=>g z i j) y 0) x 1 := by
  let g := gncWrittenMetric a0 b0 c0 h11 h12 h22
  let h := fun z=>g z i j
  let R := fun y=>chartPartial h y 1
  have E : (fun y=>christoffel g y 0 i j)=ᶠ[𝓝 x](fun y=>(-1/2)*R y) :=
    nondegenerate.mono fun y hy=>by
      change christoffel g y 0 i j=(-1/2)*R y
      rw [gnc_written_true_time_Christoffel a0 b0 c0 h11 h12 h22 y hy i j]
      change -R y/2=(-1/2)*R y
      ring
  have hdf : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (gSmooth.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have hR : DifferentiableAt ℝ R x :=
    (ContinuousLinearMap.apply ℝ ℝ (eAxis (1:Ix4))).differentiableAt.comp x hdf
  have B : chartPartial (fun y=>christoffel g y 0 i j) x 0=
        chartPartial (fun y=>(-1/2)*R y) x 0 := by
    unfold chartPartial
    rw [E.fderiv_eq]
  change chartPartial (fun y=>christoffel g y 0 i j) x 0=
    (-1/2)*chartPartial (fun y=>chartPartial h y 0) x 1
  rw [B,kn_scaling_actual_chart_partial R x (-1/2) 0 hR]
  exact congrArg (fun z:ℝ=>(-1/2)*z) (actual_scalarChartPartial_second_symm h x gSmooth 0 1)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_original_time_derivative_of_upper_time_Christoffel
