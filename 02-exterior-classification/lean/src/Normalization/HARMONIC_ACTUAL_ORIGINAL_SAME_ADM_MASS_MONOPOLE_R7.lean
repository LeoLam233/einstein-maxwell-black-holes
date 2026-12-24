import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_HARMONIC_NATIVE_ORIENTATION_R3
import TOD2_NORM_HARMONIC_ACTUAL_SAME_HARMONIC_STATE_FIRST_JET_R5
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_BOTH_POTENTIAL_FIRST_JETS_R5
import TOD2_NORM_ACTUAL_ADM_SAME_FIELD_LIMIT_R6

/-! Feed the original, unfilled, physically normalized H into the
same-chart elliptic improvement and the actual ADM flux. The proof
does not assume a metric monopole or choose a second solution. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.RestNewton EMClassification.Tod3.ChartCovariance
open scoped ContDiff Topology BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3900000 in
theorem ClassificationInput.norm_actual_original_harmonic_rest_has_same_ADM_mass_monopole_with_native_marking
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) :
    ∃ a:ℝ,∃a0:0<a,∃m:SpaceModel,∃ o:ActualOrientationOn H.outside,∃ p q:M→ℝ,
      (∀y∈H.outside,HasMFDerivAt STModel RModel p y (H.F y (H.T y))) ∧
      (∀y∈H.outside,HasMFDerivAt STModel RModel q y (actualOrientedDual o H.g H.F y (H.T y))) ∧
      (∀y∈H.outside,∀t:ℝ,p (H.flow.eval t y)=p y ∧ q (H.flow.eval t y)=q y) ∧
      (∃ Rₚ>0,∃ Cₚ>0,∀ x:SpaceModel,max (2*Rₚ) (Rₚ+1)<‖x‖ →
        ‖p (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
        ‖q (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ)) ∧
    ∃ R≥H.R,∃ V:Set SpaceTimeModel,∃ u:Ix4→SpaceModel→ℝ,
      (∀i:Ix4,ContDiff ℝ 2 (u i)) ∧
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
            (𝓝 (L.coefficient (Sum.inl (0,0))/2)) := by
  obtain ⟨a,a0,m,δ,δ0,_,δβ,δh,o,p,q,DP,DQ,PQ,Small,T,_,W,E,R,RH,c,V,u,η,η0,Q,Prices,Far,
    P,A,Pg,PF,Pa,Pb,AC,Ag,AF,Ae,Am,Ao,Ri,Li,St,Sx,Sg⟩ :=
    H.norm_actual_original_input_produces_harmonic_chart_with_native_orientation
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
  refine ⟨a,a0,m,o,p,q,DP,DQ,PQ,Small,R,RH,V,u,fun i=>(Prices i).1,P,A,Pg,PF,Pa,Pb,AC,Ag,AF,Ae,Am,Ao,
    Ri,Li,St,Sx,Sg,B,L,tail,mixed,space,?_⟩
  exact norm_actual_ADM_same_physical_sphere_mass_limit L tail

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_original_harmonic_rest_has_same_ADM_mass_monopole_with_native_marking

