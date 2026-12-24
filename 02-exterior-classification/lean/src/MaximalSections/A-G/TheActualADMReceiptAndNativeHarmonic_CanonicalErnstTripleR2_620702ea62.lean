import C30RTod5OneFixedCanonicalPhysicalErnstRecordDrivesItsOwnOriginalRestAndAllFourNativeHarmonicCoordinatesR2
import integration_tod3.RecoveryActualOriginalMarkedHarmonicReceiptAndSmallShear
import integration_tod3.RestActualOriginalPhysicalEndReceipt
import integration_tod3.RecoveryActualOuterChordEstimate

/-! Preserve, in the SAME original ADM/Maxwell/twist/product receipt,
the contraction constant and zero at the origin of the spatial harmonic
correction. The ADM and angular markings thus refer to precisely the same
solution of the original physical harmonic chart. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.RestNewton EMClassification.Tod3.ChartCovariance
open scoped NNReal ContDiff Topology BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.original_harmonic_rest_ADM_driven_by_one_fixed_canonical_ernst_and_same_small_spatial_shear
    (H:ClassificationInput (M:=M) (S:=S)) (Q₀:ActualNormalizedErnstPotentials H) (τ:ℝ) :
    ∃ a:ℝ,∃a0:0<a,∃m:SpaceModel,∃ o:ActualOrientationOn H.outside,∃ p q:M→ℝ,
      (∀y∈H.outside,HasMFDerivAt STModel RModel p y (H.F y (H.T y))) ∧
      (∀y∈H.outside,HasMFDerivAt STModel RModel q y (actualOrientedDual o H.g H.F y (H.T y))) ∧
      (∀y∈H.outside,∀t:ℝ,p (H.flow.eval t y)=p y ∧ q (H.flow.eval t y)=q y) ∧
      (∃ Rₚ>0,∃ Cₚ>0,∀ x:SpaceModel,max (2*Rₚ) (Rₚ+1)<‖x‖ →
        ‖p (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
        ‖q (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ)) ∧
    ∃ R≥H.R,∃ V:Set SpaceTimeModel,∃ u:Ix4→SpaceModel→ℝ,
      (∀i:Ix4,ContDiff ℝ 2 (u i)) ∧
      (∃k:ℝ≥0,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement u)) ∧
      (∀ i,u i 0=0) ∧
      ∃ P:RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates R),
      ∃ A:RestActualSolvedHarmonicShear P V,
        P.g=H.normActualSamePhysicalPreharmonicRestMetric a a0 m ∧
        P.F=H.normActualSamePhysicalPreharmonicRestFaraday a a0 m ∧
        P.a=H.normOriginalSameRestPotential p a a0 m ∧
        P.b=H.normOriginalSameRestPotential q a a0 m ∧
        A.coordinates=normActualRestWholeHarmonicCoordinates u ∧
        A.toPhysicalChart.metric=actualCoordinatePull A.inverseChart
          (H.normActualSamePhysicalPreharmonicRestMetric a a0 m) ∧
        A.toPhysicalChart.faraday=actualCoordinatePull A.inverseChart
          (H.normActualSamePhysicalPreharmonicRestFaraday a a0 m) ∧
        A.toPhysicalChart.electric=H.normOriginalSameRestPotential p a a0 m ∘ A.inverseChart ∧
        A.toPhysicalChart.magnetic=H.normOriginalSameRestPotential q a a0 m ∘ A.inverseChart ∧
        A.toPhysicalChart.orientation=P.σ ∧
        (∀z:SpaceTimeModel,normActualRestWholeHarmonicCoordinates u (A.inverseChart z)=z) ∧
        (∀z:SpaceTimeModel,A.inverseChart (normActualRestWholeHarmonicCoordinates u z)=z) ∧
        (∀z:SpaceTimeModel,∀s:ℝ,A.inverseChart (z+s • eAxis 0)=A.inverseChart z+s • eAxis 0) ∧
        (∀z:SpaceTimeModel,normOriginalRestDensitySpatialCL (A.inverseChart z)+
          normOriginalRestHarmonicSpatialDisplacement u (normOriginalRestDensitySpatialCL (A.inverseChart z))=
            normOriginalRestDensitySpatialCL z) ∧
        (∀ z∈V,∀p₀:M,
          H.normTailPhysicalPoint ((normOriginalRestActualFourFrame a a0 m).symm (A.inverseChart z))∈
            (extChartAt STModel p₀).source→
          A.toPhysicalChart.orientation=H.normActualPreharmonicAmbientOrientation o p₀ a a0 m (A.inverseChart z)) ∧
        ∃ B:ℝ,∃ L:RestActualCriticalPhysicalData A.toPhysicalChart τ B,
          (∀x:SpaceModel,B<‖x‖ → restTimeWrittenSlice τ x∈V) ∧
          (∀i:Ix3,L.coefficient (Sum.inl (0,i.succ))=0 ∧ L.coefficient (Sum.inl (i.succ,0))=0) ∧
          (∀i j:Ix3,L.coefficient (Sum.inl (i.succ,j.succ))=
            if i=j then L.coefficient (Sum.inl (0,0)) else 0) ∧
          Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut A.toPhysicalChart τ)) atTop
            (𝓝 (L.coefficient (Sum.inl (0,0))/2)) ∧ o=Q₀.o ∧ p=Q₀.a ∧ q=Q₀.b := by
  obtain ⟨a,a0,m,δ,δ0,_,δβ,δh,o,p,q,DP,DQ,PQ,Small,T,_,W,E,R,RH,c,V,u,η,η0,Q,Prices,Far,
    P,A,Pg,PF,Pa,Pb,AC,Ag,AF,Ae,Am,Ao,Ri,Li,St,Sx,Sg,ho,hp,hq⟩ :=
    H.norm_actual_original_harmonic_chart_keeps_the_exact_ernst_orientation_and_both_Maxwell_potentials Q₀
  obtain ⟨pR,qR⟩ := H.norm_actual_original_two_Maxwell_selected_scalar_native_jets o p q DP DQ Small
  let K:=H.normActualSamePhysicalPreharmonicRestSpatial a a0 m
  let J:SpaceModel≃L[ℝ]SpaceModel := (normOriginalRestSpatialFrame m).symm
  let X:=normOriginalRestDensitySpatialCL
  let P₁:=fun x=>a⁻¹*p (H.selectedEnd.ι (J x))
  let P₂:=fun x=>a⁻¹*q (H.selectedEnd.ι (J x))
  have β0 : 0≤H.selectedEnd.exponent/2 := div_nonneg H.selectedEnd.af.1.le (by norm_num)
  have p₁ : NormActualRestRelativeFirstJet P₁ 0 δ :=
    norm_actual_rest_relative_first_jet_at_smaller_exponent _ 0 _ _ δh
      (norm_actual_same_linear_rest_recharts_original_scalar_first_jet m a _ β0 _ pR)
  have p₂ : NormActualRestRelativeFirstJet P₂ 0 δ :=
    norm_actual_rest_relative_first_jet_at_smaller_exponent _ 0 _ _ δh
      (norm_actual_same_linear_rest_recharts_original_scalar_first_jet m a _ β0 _ qR)
  have K₀ (i j:Ix4) : NormActualRestRelativeFirstJet (fun y=>K y i j) (originalRestFlatMetric i j) δ := by
    obtain ⟨C,C0,G⟩ := W i j
    exact norm_actual_two_cartesian_jets_imply_true_relative_first_jet _ _ T _ δ C C0 δ0.le δβ.le G
  have EP (z:SpaceTimeModel) (Z:T<‖X z‖) :
      P.g z=K (X z) ∧ P.a z=P₁ (X z) ∧ P.b z=P₂ (X z) := by
    refine ⟨(congrArg (fun f:Cov2=>f z) Pg).trans (E z Z),?_ ,?_⟩
    · rw [Pa]
      unfold ClassificationInput.normOriginalSameRestPotential ClassificationInput.normOriginalSameTailPotential
      rw [norm_original_rest_four_inverse_spatial_projection]
    · rw [Pb]
      unfold ClassificationInput.normOriginalSameRestPotential ClassificationInput.normOriginalSameTailPotential
      rw [norm_original_rest_four_inverse_spatial_projection]
  obtain ⟨B,tail,init⟩ := norm_actual_same_physical_solved_harmonic_state_has_first_exterior_jet A u δ η τ T δ0
    η0.le Q AC ⟨c,Far⟩ (fun i=>(Prices i).2.1) (fun i=>(Prices i).1)
    (fun i j x=>((Prices i).2.2.1 j).1 x) (fun i j k x=>((Prices i).2.2.2 j k).1 x)
    K P₁ P₂ EP K₀ p₁ p₂
  obtain ⟨L⟩ := rest_actual_same_stationary_initial_end_gets_critical_Laplacian A.toPhysicalChart τ δ B δ0 tail init
  obtain ⟨mixed,space⟩ := rest_actual_harmonic_critical_coefficient_is_isotropic L tail
  have lip : ∃k:ℝ≥0,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement u) := by
    refine ⟨⟨η*normOriginalRestShearBudget,mul_nonneg η0.le norm_original_rest_shear_budget_nonneg⟩,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_left original_harmonic_spatial_price_no_larger_than_full_budget η0.le).trans_lt Q
    · exact norm_actual_original_rest_correction_vector_small_lipschitz u δ η δ0.le η0.le
        (fun i=>(Prices i).1) (fun i j x=>((Prices i.succ).2.2.1 j).1 x)
  refine ⟨a,a0,m,o,p,q,DP,DQ,PQ,Small,R,RH,V,u,fun i=>(Prices i).1,lip,fun i=>(Prices i).2.1,P,A,Pg,PF,Pa,Pb,AC,Ag,AF,Ae,Am,Ao,
    Ri,Li,St,Sx,Sg,B,L,tail,mixed,space,?_,ho,hp,hq⟩
  exact norm_actual_ADM_same_physical_sphere_mass_limit L tail

#print axioms original_harmonic_spatial_price_no_larger_than_full_budget
#print axioms ClassificationInput.original_harmonic_rest_ADM_driven_by_one_fixed_canonical_ernst_and_same_small_spatial_shear
end
end EMClassification

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4
open scoped NNReal Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_actual_original_harmonic_ADM_receipt_has_the_literal_fixed_canonical_Ernst_triple_and_same_spatial_shear
    (H : ClassificationInput (M:=M) (S:=S)) (Q₀:ActualNormalizedErnstPotentials H) (τ : ℝ) :
    ∃ X : RestActualOriginalPhysicalEndReceipt H τ,
      X.orientation=Q₀.o ∧ X.electric=Q₀.a ∧ X.magnetic=Q₀.b ∧ X.twist=Q₀.ψ ∧
      (∃k:ℝ≥0,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement X.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement X.u 0=0 := by
  obtain ⟨a,a0,m,o,e,b,de,db,st,small,R,RH,V,u,uC,lip,uz,P,A,Pg,PF,Pe,Pb,AC,_,_,_,_,_,Ri,Li,St,_,Sg,
    B,L,tail,mixed,space,adm,ho,he,hb⟩ :=
    H.original_harmonic_rest_ADM_driven_by_one_fixed_canonical_ernst_and_same_small_spatial_shear Q₀ τ
  subst o
  subst e
  subst b
  have uCont (i : Ix4) : Continuous (u i) := (uC i).continuous
  let ψ:=Q₀.ψ
  have dψ:=Q₀.twistDeriv
  have sψ:=Q₀.twistFlow
  have Q(s:ℝ)(x:ℝ→SpaceModel)(rad:∀ᶠ r in atTop,‖x r‖=r):
      Tendsto (fun r=>restMassActualOriginalHarmonicTwist H ψ a a0 m A.inverseChart
        (restTimeWrittenSlice s (x r))) atTop (𝓝 0) :=
    rest_mass_actual_same_original_twist_zero_on_all_moving_harmonic_rays H ψ sψ a a0 m u uCont A Ri
      Q₀.radiusTwist Q₀.Mtwist H.selectedEnd.exponent H.selectedEnd.af.1
      (fun y hy=>by simpa only [Real.norm_eq_abs] using Q₀.twistDecay y hy) s x rad
  obtain ⟨B',B'0,F,FC,FI,FO,FF,FCut⟩ := rest_mass_actual_original_DOC_product_matches_all_cofinal_harmonic_points_of_slice
    H a a0 m u uCont R B τ A AC Li Ri tail
  have D0 : normOriginalRestHarmonicSpatialDisplacement u 0=0 := by
    apply PiLp.ext
    intro i
    rw [norm_original_rest_harmonic_spatial_displacement_coord,uz]
    rfl
  exact ⟨{
    a := a
    a0 := a0
    m := m
    orientation := Q₀.o
    electric := Q₀.a
    magnetic := Q₀.b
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
    simultaneousCut := FCut },rfl,rfl,rfl,rfl,lip,D0⟩

theorem the_bare_original_input_produces_one_canonical_Ernst_and_one_actual_ADM_receipt_writing_the_same_three_original_fields_and_clock
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ) :
    ∃ Q₀:ActualNormalizedErnstPotentials H,∃ D:RestActualOriginalPhysicalEndReceipt H τ,
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      (∃k:ℝ≥0,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement D.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement D.u 0=0 :=by
  obtain ⟨Q₀⟩:=actual_normalized_Ernst_potentials_from_original_input H
  exact ⟨Q₀,the_actual_original_harmonic_ADM_receipt_has_the_literal_fixed_canonical_Ernst_triple_and_same_spatial_shear H Q₀ τ⟩

#print axioms the_actual_original_harmonic_ADM_receipt_has_the_literal_fixed_canonical_Ernst_triple_and_same_spatial_shear
#print axioms the_bare_original_input_produces_one_canonical_Ernst_and_one_actual_ADM_receipt_writing_the_same_three_original_fields_and_clock
end
end EMClassification.Tod3.RestHarmonic
