import integration_tod3.StationaryMaxwellActualChart

/-! The actual closed complex Faraday form in the original
Gaussian-null chart yields the two exact radial rows of C30R
L2101. No coefficient closure or independent Maxwell model. -/
namespace EMClassification.WedgeEdge
open Filter Function
open EMClassification.Tod3.StationaryTransform
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem gnc_closed_actual_skew_derivative
    (F:SpaceTimeModel→Two) (x:SpaceTimeModel)
    (A:∀ᶠ y in 𝓝 x,skew (F y)) (i j k:Ix)
    (D:DifferentiableAt ℝ (fun y=>F y j i) x) :
    dSlot (fun y=>F y i j) x k= -dSlot (fun y=>F y j i) x k := by
  have h : (fun y=>F y i j)=ᶠ[𝓝 x](fun y=> -F y j i) :=
    A.mono fun y hy=>hy i j
  unfold dSlot
  rw [h.fderiv_eq]
  exact congrArg (fun L:SpaceTimeModel→L[ℝ]ℂ=>L (eAxis k)) D.hasFDerivAt.neg.fderiv

theorem gnc_original_closed_Faraday_radial_X
    (F:SpaceTimeModel→Two) (x:SpaceTimeModel)
    (A:∀ᶠ y in 𝓝 x,skew (F y)) (D:∀ i j,DifferentiableAt ℝ (fun y=>F y i j) x)
    (C:dTwo (dChartTwo F x)=0) (a:Ix) :
    dSlot (fun y=>F y 0 a) x 1 =
      dSlot (fun y=>F y 1 a) x 0+dSlot (fun y=>F y 0 1) x a := by
  have h := congrFun (congrFun (congrFun C 0) 1) a
  change dSlot (fun y=>F y 1 a) x 0+dSlot (fun y=>F y a 0) x 1+
      dSlot (fun y=>F y 0 1) x a=0 at h
  rw [gnc_closed_actual_skew_derivative F x A a 0 1 (D 0 a)] at h
  linear_combination -h

theorem gnc_original_closed_Faraday_radial_B
    (F:SpaceTimeModel→Two) (x:SpaceTimeModel)
    (A:∀ᶠ y in 𝓝 x,skew (F y)) (D:∀ i j,DifferentiableAt ℝ (fun y=>F y i j) x)
    (C:dTwo (dChartTwo F x)=0) (a b:Ix) :
    dSlot (fun y=>F y a b) x 1 =
      dSlot (fun y=>F y 1 b) x a-dSlot (fun y=>F y 1 a) x b := by
  have h := congrFun (congrFun (congrFun C 1) a) b
  change dSlot (fun y=>F y a b) x 1+dSlot (fun y=>F y b 1) x a+
      dSlot (fun y=>F y 1 a) x b=0 at h
  rw [gnc_closed_actual_skew_derivative F x A b 1 a (D 1 b)] at h
  linear_combination h

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_closed_actual_skew_derivative
#print axioms EMClassification.WedgeEdge.gnc_original_closed_Faraday_radial_X
#print axioms EMClassification.WedgeEdge.gnc_original_closed_Faraday_radial_B
