import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_COVARIANT_KOSZUL_CONTORSION_WITH_ITS_METRIC_LOWERED_SHIFT_ACTUAL_CURVATURE_DENSITY_AND_RAISED_OUTPUT_HAS_EXACT_H7F25BC2F0F_M99
import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 SpinClifford PairedGeometry Matrix
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "E" => SpaceTimeModel

def knActualNonlinearPhysicalRaisedHorizontalConnection (G:Cov2) (e:Ix3→E→E) (h:SpatialCov2)
    (π:E→SpaceModel) (i j k:Ix3) (z:E):ℝ:=
  ∑l:Ix3,(h (π z))⁻¹ k l*chartB G z (normChartNabla G (e j) z (e i z)) (e l z)

theorem kn_actual_each_true_nonlinear_quotient_physical_horizontal_coordinate_frame_owns_the_real_projected_connection_as_its_three_dimensional_Christoffel_plus_the_correct_metric_contorsion
    (G:Cov2) (Y:E→E) (e:Ix3→E→E) (h:SpatialCov2) (π:E→SpaceModel)
    (X c:SpaceModel→V3) (z:E)
    (dπ:DifferentiableAt ℝ π z) (M:MetricConnectionAt G z) (D:∀i,DifferentiableAt ℝ (e i) z)
    (dh:∀a b,DifferentiableAt ℝ (fun y=>h y a b) (π z))
    (sym:∀a b,(fun t=>h t a b)=ᶠ[𝓝 (π z)](fun t=>h t b a))
    (axis:∀i,fderiv ℝ π z (e i z)=endUnitAxis i)
    (met:∀i j,(fun w=>chartB G w (e i w) (e j w))=ᶠ[𝓝 z](fun w=>h (π w) i j))
    (shift:∀i,chartB G z (Y z) (e i z)=(h (π z) *ᵥ X (π z)) i)
    (br:∀i j,chartTrueFieldBracket (e i) (e j) z=
      (actualHorizontalChartDensity h (π z) • horizontalCurvatureMatrix (c (π z))) i j • Y z)
    (i j k:Ix3):
    knActualNonlinearPhysicalRaisedHorizontalConnection G e h π i j k z=actualHorizontalSpatialGammaSlots h i j k (π z)+
      knActualNativeRaisedPhysicalContorsion h (actualHorizontalChartDensity h) X c i j k (π z):=by
  let y:=π z
  let δ:=fun a b d:Ix3=>normCutSpatialPartial (fun t=>h t b d) y a
  let Q:=actualHorizontalChartDensity h y • horizontalCurvatureMatrix (c y)
  have PD(a b d:Ix3):chartFieldPairDeriv G (e a) (e b) (e d) z=δ a b d:=by
    unfold chartFieldPairDeriv
    rw [(met b d).fderiv_eq]
    have ch:=((dh b d).hasFDerivAt.comp z dπ.hasFDerivAt).fderiv
    change fderiv ℝ (fun w:E=>h (π w) b d) z=_ at ch
    rw [ch,ContinuousLinearMap.comp_apply,axis]
    rfl
  have δsym(a b d:Ix3):δ a b d=δ a d b:=
    congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis a)) (sym b d).fderiv_eq
  have L(l:Ix3):chartB G z (normChartNabla G (e j) z (e i z)) (e l z)=
      horizontalCoordinateKoszul δ i j l+knActualNativeLowerContorsionSlots Q (h y *ᵥ X y) i j l:=by
    have t:=actualHorizontalProjectedConnection G z M Y e δ Q D PD br i j l
    dsimp only at t
    rw [shift,shift,shift] at t
    change _-_=knActualNativeLowerContorsionSlots Q (h y *ᵥ X y) i j l at t
    linarith only [t]
  unfold knActualNonlinearPhysicalRaisedHorizontalConnection knActualNativeRaisedPhysicalContorsion
  simp_rw [L,mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [show actualHorizontalSpatialGammaSlots h i j k (π z)=_ from norm_original_true_spatial_Christoffel_axes h (π z) k i j]
  apply Finset.sum_congr rfl
  intro l _
  change (h y)⁻¹ k l*((δ i j l+δ j l i-δ l i j)/2)=(h y)⁻¹ k l*(δ i j l+δ j i l-δ l i j)/2
  rw [δsym j l i]
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_each_true_nonlinear_quotient_physical_horizontal_coordinate_frame_owns_the_real_projected_connection_as_its_three_dimensional_Christoffel_plus_the_correct_metric_contorsion
