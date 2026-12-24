import integration_tod3.RestActualOriginalDOCHarmonicCofinalSlice
import integration_tod3.RestActualOriginalHarmonicTwistNormalization
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_SAME_ADM_MASS_MONOPOLE_R7

/-! Actual original-input C30R end receipt, before choosing mass
units or duality phase. The original Maxwell/Ernst primitives,
same ADM monopole, native orientation, same harmonic shear and
physical stationary product are produced on one tuple. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

structure RestActualOriginalPhysicalEndReceipt (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) where
  a : ℝ
  a0 : 0<a
  m : SpaceModel
  orientation : ActualOrientationOn H.outside
  electric : M→ℝ
  magnetic : M→ℝ
  twist : M→ℝ
  dElectric : ∀ y∈H.outside,HasMFDerivAt STModel RModel electric y (H.F y (H.T y))
  dMagnetic : ∀ y∈H.outside,HasMFDerivAt STModel RModel magnetic y
    (actualOrientedDual orientation H.g H.F y (H.T y))
  dTwist : ∀ y∈H.outside,HasMFDerivAt STModel RModel twist y
    (actualCorrectedTwistTwo H orientation electric magnetic y (H.T y))
  potentialsStationary : ∀ y∈H.outside,∀ t : ℝ,
    electric (H.flow.eval t y)=electric y ∧ magnetic (H.flow.eval t y)=magnetic y
  twistStationary : ∀ y∈H.outside,∀ t : ℝ,twist (H.flow.eval t y)=twist y
  preRadius : ℝ
  preRadiusBound : H.R≤preRadius
  V : Set SpaceTimeModel
  u : Ix4→SpaceModel→ℝ
  uC : ∀ i,ContDiff ℝ 2 (u i)
  P : RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates preRadius)
  A : RestActualSolvedHarmonicShear P V
  preMetric : P.g=H.normActualSamePhysicalPreharmonicRestMetric a a0 m
  preFaraday : P.F=H.normActualSamePhysicalPreharmonicRestFaraday a a0 m
  preElectric : P.a=H.normOriginalSameRestPotential electric a a0 m
  preMagnetic : P.b=H.normOriginalSameRestPotential magnetic a a0 m
  coords : A.coordinates=normActualRestWholeHarmonicCoordinates u
  right : ∀ z,normActualRestWholeHarmonicCoordinates u (A.inverseChart z)=z
  left : ∀ z,A.inverseChart (normActualRestWholeHarmonicCoordinates u z)=z
  time : ∀ (z : SpaceTimeModel) (t : ℝ),A.inverseChart (z+t • eAxis 0)=A.inverseChart z+t • eAxis 0
  ambientOrientation : ∀ z∈V,∀ p : M,
    H.normTailPhysicalPoint ((normOriginalRestActualFourFrame a a0 m).symm (A.inverseChart z))∈
      (extChartAt STModel p).source →
      A.toPhysicalChart.orientation=H.normActualPreharmonicAmbientOrientation orientation p a a0 m (A.inverseChart z)
  cutRadius : ℝ
  critical : RestActualCriticalPhysicalData A.toPhysicalChart τ cutRadius
  cutDomain : ∀ x : SpaceModel,cutRadius<‖x‖→ restTimeWrittenSlice τ x∈V
  criticalMixed : ∀ i : Ix3,critical.coefficient (Sum.inl (0,i.succ))=0 ∧
    critical.coefficient (Sum.inl (i.succ,0))=0
  criticalSpatial : ∀ i j : Ix3,critical.coefficient (Sum.inl (i.succ,j.succ))=
    if i=j then critical.coefficient (Sum.inl (0,0)) else 0
  adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut A.toPhysicalChart τ)) atTop
    (𝓝 (critical.coefficient (Sum.inl (0,0))/2))
  twistNormalized : ∀ s : ℝ,∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r) →
    Tendsto (fun r=>restMassActualOriginalHarmonicTwist H twist a a0 m A.inverseChart
      (restTimeWrittenSlice s (x r))) atTop (𝓝 0)
  productRadius : ℝ
  productRadiusPos : 0<productRadius
  product : (ℝ × OrbitSpace H.flow H.outside) ≃ H.actualOutsideOpen
  productSmooth :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff (RModel.prod CutModel) STModel ∞ product
  productInverseSmooth :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff STModel (RModel.prod CutModel) ∞ product.symm
  orbit : ∀ t q,H.actualOrbitProjection (product (t,q))=q
  flow : ∀ t q,(product (t,q)).val=H.flow.eval t (product (0,q)).val
  simultaneousCut : ∀ y : SpaceModel,productRadius<‖y‖→
    let x := restTimeWrittenSlice τ y
    let old := (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 m).symm
      (A.inverseChart x))).2
    x∈V ∧ H.R<‖old‖ ∧ H.TailFloor old ∧ ∀ k : H.FarLabel,k.val=old→
      (product (0,H.actualTailQuotient k)).val=
        restMassActualOriginalHarmonicTailPoint H a a0 m A.inverseChart x

theorem rest_mass_actual_original_input_has_one_physical_ADM_twist_and_product
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) :
    Nonempty (RestActualOriginalPhysicalEndReceipt H τ) := by
  obtain ⟨a,a0,m,o,e,b,de,db,st,small,R,RH,V,u,uC,P,A,Pg,PF,Pe,Pb,AC,_,_,_,_,_,Ri,Li,St,_,Sg,
    B,L,tail,mixed,space,adm⟩ :=
    H.norm_actual_original_harmonic_rest_has_same_ADM_mass_monopole_with_native_marking τ
  obtain ⟨S,_,T,_,price⟩ := small
  let C := max 0 (originalPotentialPrice T (H.selectedEnd.exponent/2))
  have C0 : 0≤C := le_max_left _ _
  have W (x : SpaceModel) (xh : max (2*S) (S+1)<‖x‖) :
      ‖e (H.selectedEnd.ι x)‖≤C*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
      ‖b (H.selectedEnd.ι x)‖≤C*‖x‖^(-H.selectedEnd.exponent/2:ℝ) := by
    have E := mul_le_mul_of_nonneg_right (le_max_right 0 (originalPotentialPrice T (H.selectedEnd.exponent/2)))
      (Real.rpow_nonneg (norm_nonneg x) (-H.selectedEnd.exponent/2))
    exact ⟨(price x xh).1.trans E,(price x xh).2.trans E⟩
  have uCont (i : Ix4) : Continuous (u i) := (uC i).continuous
  obtain ⟨ψ,dψ,sψ,Q⟩ := rest_mass_actual_same_original_twist_produces_normalized_harmonic_scalar
    H o e b de db (max (2*S) (S+1)) C C0 W a a0 m u uCont A Ri
  obtain ⟨B',B'0,F,FC,FI,FO,FF,FCut⟩ := rest_mass_actual_original_DOC_product_matches_all_cofinal_harmonic_points_of_slice
    H a a0 m u uCont R B τ A AC Li Ri tail
  exact ⟨{
    a := a
    a0 := a0
    m := m
    orientation := o
    electric := e
    magnetic := b
    twist := ψ
    dElectric := de
    dMagnetic := db
    dTwist := dψ
    potentialsStationary := st
    twistStationary := sψ
    preRadius := R
    preRadiusBound := RH
    V := V
    u := u
    uC := uC
    P := P
    A := A
    preMetric := Pg
    preFaraday := PF
    preElectric := Pe
    preMagnetic := Pb
    coords := AC
    right := Ri
    left := Li
    time := St
    ambientOrientation := Sg
    cutRadius := B
    critical := L
    cutDomain := tail
    criticalMixed := mixed
    criticalSpatial := space
    adm := adm
    twistNormalized := Q
    productRadius := B'
    productRadiusPos := B'0
    product := F
    productSmooth := FC
    productInverseSmooth := FI
    orbit := FO
    flow := FF
    simultaneousCut := FCut }⟩

#print axioms rest_mass_actual_original_input_has_one_physical_ADM_twist_and_product
end
end EMClassification.Tod3.RestHarmonic
