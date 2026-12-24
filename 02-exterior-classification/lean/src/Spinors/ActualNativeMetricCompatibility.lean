import integration_tod3.SpinActualSpaceCubeVolume
import integration_tod3.SpinActualWeakSmooth
import TOD2_NORM_SPATIAL_CHRISTOFFEL

/-! Exact native three-dimensional physical connection entering the
spin construction. The frame uses no artificial coefficient:
the same normal-cut Christoffel derivative preserves the original h
and its true spatial directions agree with the written cube axes. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter SpinWeak SpinCompactness
open scoped Topology BigOperators
noncomputable section

def actualNativeSpinGamma (h : SpatialCov2) (i : Ix3) (x : SpaceModel) :
    Matrix Ix3 Ix3 ℝ :=
  fun k j=>normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k

def actualNativeSpinMetricPartial (h : SpatialCov2) (i : Ix3) (x : SpaceModel) :
    Matrix Ix3 Ix3 ℝ :=
  fun k j=>normCutSpatialPartial (fun y=>h y k j) x i

theorem actual_native_axis_maps_to_spin_axis (i : Ix3) :
    actualSpaceCubeCL (endUnitAxis i)=cubeCoordinate i := by
  fin_cases i <;> rfl

theorem actual_native_spin_scalar_partial_transport (p : SpaceModel→ℝ)
    (x : SpaceModel) (i : Ix3) (hp : DifferentiableAt ℝ p x) :
    chartDirectional (cubeCoordinate i) (fun y=>p (actualSpaceCubeCL.symm y))
      (actualSpaceCubeCL x)=normCutSpatialPartial p x i := by
  let L := actualSpaceCubeCL
  have H : HasFDerivAt p (fderiv ℝ p x) (L.symm (L x)) := by
    simpa only [L.symm_apply_apply] using hp.hasFDerivAt
  have P := H.comp (L x) L.symm.hasFDerivAt
  change HasFDerivAt (fun y=>p (L.symm y)) ((fderiv ℝ p x).comp L.symm.toContinuousLinearMap)
    (L x) at P
  unfold chartDirectional normCutSpatialPartial
  change fderiv ℝ (fun y=>p (L.symm y)) (L x) (cubeCoordinate i)=_
  rw [P.fderiv,ContinuousLinearMap.comp_apply,←actual_native_axis_maps_to_spin_axis]
  change fderiv ℝ p x (L.symm (L (endUnitAxis i)))=_
  rw [L.symm_apply_apply]

theorem actual_native_spin_Christoffel_lowers
    (h : SpatialCov2) (i j k : Ix3) (x : SpaceModel) (hd : IsUnit (h x).det) :
    (h x*actualNativeSpinGamma h i x) k j=
      (normCutSpatialPartial (fun y=>h y j k) x i+
       normCutSpatialPartial (fun y=>h y i k) x j-
       normCutSpatialPartial (fun y=>h y i j) x k)/2 := by
  let K : Matrix Ix3 Ix3 ℝ := fun l b=>
    (normCutSpatialPartial (fun y=>h y b l) x i+
     normCutSpatialPartial (fun y=>h y i l) x b-
     normCutSpatialPartial (fun y=>h y i b) x l)/2
  have Kread : actualNativeSpinGamma h i x=(h x)⁻¹*K := by
    ext a b
    rw [actualNativeSpinGamma,norm_original_true_spatial_Christoffel_axes,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun l _=>by unfold K; ring)
  rw [Kread,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hd,Matrix.one_mul]

theorem actual_native_spin_metric_compatible
    (h : SpatialCov2) (i : Ix3) (x : SpaceModel) (hd : IsUnit (h x).det)
    (hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y) :
    actualNativeSpinMetricPartial h i x=
      (actualNativeSpinGamma h i x).transpose*h x+h x*actualNativeSpinGamma h i x := by
  have d (j k l : Ix3) :
      normCutSpatialPartial (fun y=>h y j k) x l=
        normCutSpatialPartial (fun y=>h y k j) x l := by
    have H : (fun y=>h y j k)=ᶠ[𝓝 x] fun y=>h y k j := by
      filter_upwards [hs] with y hy
      exact congrArg (fun Q : Matrix Ix3 Ix3 ℝ=>Q k j) hy
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis l)) H.fderiv_eq
  have trans : (actualNativeSpinGamma h i x).transpose*h x=
      (h x*actualNativeSpinGamma h i x).transpose := by
    rw [Matrix.transpose_mul,hs.self_of_nhds]
  rw [trans]
  ext j k
  change normCutSpatialPartial (fun y=>h y j k) x i=
    (h x*actualNativeSpinGamma h i x) k j+(h x*actualNativeSpinGamma h i x) j k
  rw [actual_native_spin_Christoffel_lowers h i k j x hd,
    actual_native_spin_Christoffel_lowers h i j k x hd,d k j i]
  ring

#print axioms actual_native_axis_maps_to_spin_axis
#print axioms actual_native_spin_scalar_partial_transport
#print axioms actual_native_spin_Christoffel_lowers
#print axioms actual_native_spin_metric_compatible
end
end EMClassification.Tod3.SpinClifford
