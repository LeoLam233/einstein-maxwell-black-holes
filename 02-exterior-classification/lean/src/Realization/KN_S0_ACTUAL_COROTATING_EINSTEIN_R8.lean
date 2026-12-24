import TOD2_REALIZATION_KN_S0_ACTUAL_PRODUCT_REGULARITY_R7
import integration_tod3.StationaryActualCoordinateEM

/-! Same genuine covariant Ricci and electromagnetic stress after
the original azimuth shear. No hypothesis about original KN
Einstein appears in this endpoint theorem. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_sZero_actual_product_pull_solves_Einstein
    (P:Parameters) (x:SpaceTimeModel) (hx:x∈actualKNPositiveOrientationBox (outer P)) (i j:Ix4) :
    let G := seedPhysicalProductField (radialDelta P) seedPhysicalSpinIndependentSphere
    let F : Cov2 := fun _=>actualKNSeedElectricTwo
    let p := knSeedActualCorotatingChart P.spin
    ricci (actualCoordinatePull p G) x i j=
      2*emStress (actualCoordinatePull p G) (actualCoordinatePull p F) x i j := by
  let O := actualKNPositiveOrientationBox (outer P)
  let G := seedPhysicalProductField (radialDelta P) seedPhysicalSpinIndependentSphere
  let F : Cov2 := fun _=>actualKNSeedElectricTwo
  let p := knSeedActualCorotatingChart P.spin
  let G' := actualCoordinatePull p G
  let F' := actualCoordinatePull p F
  let J := actualChartJacobian p x
  have Oo : IsOpen O := (kn_off_axis_actual_box_open_and_convex (outer P)).1
  have pO : MapsTo p O O := kn_sZero_actual_corotating_preserves_full_box (outer P) P.spin
  have jU (y:SpaceTimeModel) (_:y∈O) : IsUnit (actualChartJacobian p y).det :=
    kn_sZero_actual_corotating_jacobian_unit P.spin y
  obtain ⟨C,D,S⟩ := kn_sZero_actual_product_coefficients_smooth_and_det P
  have neg (y:SpaceTimeModel) (hy:y∈O) : (G y).det<0 := by rw [D y hy];norm_num
  have U (y:SpaceTimeModel) (hy:y∈O) : IsUnit (G y).det :=
    isUnit_iff_ne_zero.mpr (neg y hy).ne
  have U' : IsUnit (G' x).det := isUnit_iff_ne_zero.mpr
    (actual_coordinatePull_negative_det G p x (neg (p x) (pO hx)) (jU x hx)).ne
  have R := actual_coordinate_Ricci_pull G p O O Oo Oo p.contDiff.contDiffOn pO jU C S U x hx i j
  have M : Matrix.of (ricci G (p x))=(2:ℝ) • Matrix.of (emStress G F (p x)) := by
    ext i j
    exact kn_sZero_exact_physical_product_Einstein_electric P (p x) (pO hx) i j
  have E := actualEmStress_covariant G G' F F' (p x) x J (U (p x) (pO hx)) U' (jU x hx) rfl rfl
  have S0 := congrArg (fun A:FourMatrix=>A i j) E
  change ricci G' x i j=2*emStress G' F' x i j
  change ricci G' x i j=(J.transpose*Matrix.of (ricci G (p x))*J) i j at R
  rw [R,M,Matrix.mul_smul,Matrix.smul_mul]
  change 2*(J.transpose*Matrix.of (emStress G F (p x))*J) i j=2*emStress G' F' x i j
  exact congrArg (fun z:ℝ=>2*z) S0.symm

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_actual_product_pull_solves_Einstein
