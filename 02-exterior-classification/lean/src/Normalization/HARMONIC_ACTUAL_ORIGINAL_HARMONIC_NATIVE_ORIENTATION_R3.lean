import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_INPUT_PHYSICAL_REST_CHART_R9
import TOD2_NORM_HARMONIC_ACTUAL_PREHARMONIC_FULL_NATIVE_ORIENTATION_R2
import TOD2_NORM_HARMONIC_ACTUAL_PHYSICAL_REST_EXISTENCE_GLOBAL_INVERSE


/-! The actual four harmonic chart functions are now produced on an
original input. This identifies the original g/F and both original
Maxwell primitives in the same harmonic coordinates. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3200000 in
theorem ClassificationInput.norm_actual_original_input_produces_harmonic_chart_with_native_orientation
    (H:ClassificationInput (M:=M) (S:=S)) :
    ∃ a:ℝ,∃a0:0<a,∃m:SpaceModel,∃ δ>0,δ<1 ∧ δ<H.selectedEnd.exponent ∧ δ≤H.selectedEnd.exponent/2 ∧
    ∃ o:ActualOrientationOn H.outside,∃ p q:M→ℝ,
      (∀y∈H.outside,HasMFDerivAt STModel RModel p y (H.F y (H.T y))) ∧
      (∀y∈H.outside,HasMFDerivAt STModel RModel q y (actualOrientedDual o H.g H.F y (H.T y))) ∧
      (∀y∈H.outside,∀t:ℝ,p (H.flow.eval t y)=p y ∧ q (H.flow.eval t y)=q y) ∧
      (∃ Rₚ>0,∃ Cₚ>0,∀ x:SpaceModel,max (2*Rₚ) (Rₚ+1)<‖x‖ →
        ‖p (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
        ‖q (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ)) ∧
    ∃ T≥H.R,
      (∀i j:Ix4,∃K≥0,NormActualRelativeEndTwoJet
          (fun y=>H.normActualSamePhysicalPreharmonicRestSpatial a a0 m y i j) (originalRestFlatMetric i j)
          {x:SpaceModel|T<‖x‖} H.selectedEnd.exponent K) ∧
      (∀z:SpaceTimeModel,T<‖normOriginalRestDensitySpatialCL z‖→
        H.normActualSamePhysicalPreharmonicRestMetric a a0 m z=
          H.normActualSamePhysicalPreharmonicRestSpatial a a0 m (normOriginalRestDensitySpatialCL z)) ∧
    ∃ R≥H.R,∃c:ℝ,∃V:Set SpaceTimeModel,∃ u:Ix4→SpaceModel→ℝ,∃η>0,
      η*normActualRestWholeShearBudget<1 ∧
      (∀i:Ix4,ContDiff ℝ 2 (u i) ∧ u i 0=0 ∧
        (∀j:Ix3,NormHarmonicSourcePrice δ (1/2) η (graphDir (endUnitAxis j) (u i))) ∧
        ∀j l:Ix3,NormHarmonicSourcePrice (1+δ) (1/2) η
          (graphDir (endUnitAxis j) (graphDir (endUnitAxis l) (u i)))) ∧
      normActualRestPhysicalFarCoordinates c⊆V ∧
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
        (∀ z:SpaceTimeModel,normActualRestWholeHarmonicCoordinates u (A.inverseChart z)=z) ∧
        (∀ z:SpaceTimeModel,A.inverseChart (normActualRestWholeHarmonicCoordinates u z)=z) ∧
        (∀ z:SpaceTimeModel,∀s:ℝ,A.inverseChart (z+s • eAxis 0)=A.inverseChart z+s • eAxis 0) ∧
        (∀ z:SpaceTimeModel,normOriginalRestDensitySpatialCL (A.inverseChart z)+
          normOriginalRestHarmonicSpatialDisplacement u (normOriginalRestDensitySpatialCL (A.inverseChart z))=
            normOriginalRestDensitySpatialCL z) ∧
        (∀ z∈V,∀p₀:M,
          H.normTailPhysicalPoint ((normOriginalRestActualFourFrame a a0 m).symm (A.inverseChart z))∈
            (extChartAt STModel p₀).source→
          A.toPhysicalChart.orientation=H.normActualPreharmonicAmbientOrientation o p₀ a a0 m (A.inverseChart z)) := by
  obtain ⟨a,a0,m,T,TH,W,E⟩ := H.norm_actual_original_preharmonic_rest_metric_two_jets
  obtain ⟨R₀,R₀T,o,p,q,DP,DQ,PQ,Small,N,NG,NF,NP,NQ,Sg⟩ :=
    H.norm_actual_preharmonic_original_fields_with_native_orientation a a0 m T
  let β:=H.selectedEnd.exponent
  have β0 : 0<β := H.selectedEnd.af.1
  let δ:=min (β/2) (1/2)
  have δ0 : 0<δ := lt_min (by linarith) (by norm_num)
  have δ1 : δ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have δβ : δ<β := (min_le_left _ _).trans_lt (by linarith)
  let G:=H.normActualSamePhysicalPreharmonicRestSpatial a a0 m
  have E₀ (z:SpaceTimeModel) (Z:R₀<‖normOriginalRestDensitySpatialCL z‖) :
      N.g z=G (normOriginalRestDensitySpatialCL z) := by
    rw [NG]
    exact E z (R₀T.trans_lt Z)
  have D (y:SpaceModel) (Y:R₀<‖y‖) :
      normOriginalRestDensityTimeZero y∈normActualRestPhysicalFarCoordinates R₀ := by
    change R₀<‖normOriginalRestDensitySpatialCL (normOriginalRestDensityTimeZero y)‖
    rwa [norm_actual_original_density_timeZero_reads_same_X]
  have GS (i j:Ix4) : ContDiffOn ℝ ∞ (fun y=>G y i j) {x:SpaceModel|R₀<‖x‖} := by
    have P := (N.gSmooth i j).comp norm_actual_original_density_timeZero_smooth.contDiffOn D
    apply P.congr
    intro y Y
    have Z := E₀ (normOriginalRestDensityTimeZero y) (D y Y)
    rw [norm_actual_original_density_timeZero_reads_same_X] at Z
    exact (congrArg (fun C:FourMatrix=>C i j) Z).symm
  have W₀ (i j:Ix4) : ∃K≥0,NormActualRelativeEndTwoJet (fun y=>G y i j)
      (originalRestFlatMetric i j) {x:SpaceModel|R₀<‖x‖} β K := by
    obtain ⟨K,K0,L⟩ := W i j
    exact ⟨K,K0,fun x X=>L x (R₀T.trans_lt X)⟩
  obtain ⟨R,RR,c,V,u,η,η0,SmallPrice,Prices,Far,I,Inv₁,Inv₂,Invt,Invs,P,Pg,PF,Pa,Pb,Pσ,A,AC,AI,
    Ag,AF,Ae,Am,Ao⟩ :=
    norm_actual_original_smooth_preharmonic_rest_produces_same_harmonic_chart_with_global_inverse
      G R₀ β δ (1/2) δ0 δ1 δβ (by norm_num) (by norm_num) N GS W₀ E₀
  refine ⟨a,a0,m,δ,δ0,δ1,δβ,min_le_left _ _,o,p,q,DP,DQ,PQ,Small,T,TH,W,E,R,TH.trans (R₀T.trans RR.le),c,V,u,η,η0,SmallPrice,
    Prices,Far,P,A,Pg.trans NG,PF.trans NF,Pa.trans NP,Pb.trans NQ,AC,?_⟩
  have Aori : A.toPhysicalChart.orientation=P.σ := Ao.trans Pσ.symm
  refine ⟨?_,?_,?_,?_,Aori,?_,?_,?_,?_,?_⟩
  · simpa only [AI,NG] using Ag
  · simpa only [AI,NF] using AF
  · simpa only [AI,NP] using Ae
  · simpa only [AI,NQ] using Am
  · simpa only [AI] using Inv₁
  · simpa only [AI] using Inv₂
  · simpa only [AI] using Invt
  · simpa only [AI] using Invs
  · intro z Z p₀ hz
    have XX := A.inverse_maps Z
    have X₀ : A.inverseChart z∈normActualRestPhysicalFarCoordinates R₀ := by
      change R₀<‖normOriginalRestDensitySpatialCL (A.inverseChart z)‖
      exact RR.trans XX
    exact Aori.trans (Pσ.trans (Sg _ X₀ p₀ hz))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_original_input_produces_harmonic_chart_with_native_orientation


