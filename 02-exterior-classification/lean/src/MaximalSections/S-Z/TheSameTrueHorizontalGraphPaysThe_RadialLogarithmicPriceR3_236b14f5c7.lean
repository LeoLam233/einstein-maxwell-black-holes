import C30RTod5TheSameFinalHorizontalSectionReadsItsLiteralPhysicalHarmonicGramThroughItsOwnCartesianHeightSlopeR2
import C30RTod5TheSameOriginalHarmonicADMMassPaysItsTrueNormalizedOpticalRadiusAndItsOwnSmoothPositiveFloor
import C30RTod5TheSameOpticalRadiusPaysEveryWordOfItsTrueRadialLogarithmicConormalR4
import C30RTod5TheActualOpticalRankOneMetricPaysBothOfItsTrueConformalAndCylindricalErrorsAtAllOrdersR4
import C30RTod5TheOriginalHarmonicADMTailPaysTheFourPhysicalRawCoefficientSlotsAndAUniformPositiveOpticalRadiusR3
import C30RTod5TheSameActualAffineAnnularWordsReturnEveryPhysicalFrechetRateWithoutChangingTheHeightOrItsPoleR2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux Tod3.PairedGeometry
open Tod3.SpinEnd Tod3.Recovery Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform
open Tod3.C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem c30rTod5_the_same_final_original_graph_pays_both_physical_outer_Gram_errors_and_the_actual_radial_logarithmic_error
    (D:RestActualOriginalPhysicalEndReceipt H τ)(mp:0<D.sameADMMass)
    (σ:Q→H.actualOutsideOpen)(sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas Q)(φ:ℝ)
    (P:Q→ActualPairSlot)(K:Q→M3)(Ef X db:Q→V3)(b:Q→ℝ)
    (η:(x:M)→TVec x)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C φ q (P q) (K q) (Ef q) (X q) (db q) (b q))
    (R₀:ℝ)(k:OpenPartialHomeomorph Q SpaceModel)
    (mark:JointOriginalHarmonicMark H D R₀ k)
    (cut:∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (vInf Rheight:ℝ):
    letI:=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=Tod3.Recovery.knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
    let u:=fun y=>(D.a⁻¹)⁻¹*(D.product.symm (σ (k.symm y))).1-vInf
    let F:=D.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let U:=actualWeakErnstU (fun y=>F.ernst ψ (Z y))
    let f:=fun y=> -(F.metric (Z y) 0 0)
    let Λ:=fun y=>Real.sqrt (f y/Complex.normSq (U y))
    let γ:=fun y=>restActualPhysicalOrbitMetric F.metric (Z y)
    let θ:=fun y=>restActualPhysicalOrbitShift F.metric (Z y)
    let s:=fun y=>f y/((1-f y)*Λ y)
    let W:=fun y i=>s y*(normCutSpatialPartial u y i+θ y i)
    let h:=originalSelectedHarmonicMetric C k
    ContMDiff CutModel STModel ∞ σ →
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i) →
    (∀p z,z∈(C.chart p).target→∀x:Tangent,x≠0→0<spinPhysicalQuadratic (C.metric p z) x) →
    (∀p,met (κ p) (η (κ p)) (η (κ p))= -1) →
    (∀p,∀w:TangentSpace CutModel p,met (κ p) (η (κ p)) (mfderiv CutModel STModel κ p w)=0) →
    (∀p,0<N p) → (∀p,(P p).n=N p) →
    ContDiffOn ℝ ∞ u (restActualExteriorOpen Rheight) →
    (∀i:Ix3,actualOuterAllCartesianWeightedRates (fun x=>W x i) 2 actualOuterLogWeight) →
    let χ:=fun x:SpaceModel=>‖x‖^2/(Λ x)^2
    ∃ R≥R₀,1≤R ∧
      (∀i j,ContDiffOn ℝ ∞ (fun x=>(Λ x)^2*h x i j) (restActualExteriorOpen R) ∧
        actualOuterAllCartesianWeightedRates (fun x=>(Λ x)^2*h x i j-(1:Matrix Ix3 Ix3 ℝ) i j)
          2 c30rTod5TruePhysicalLogSquareWeight) ∧
      (∀i j,ContDiffOn ℝ ∞ (fun x=>‖x‖^2*h x i j) (restActualExteriorOpen R) ∧
        actualOuterAllCartesianWeightedRates (fun x=>‖x‖^2*h x i j-D.sameADMMass^2*(1:Matrix Ix3 Ix3 ℝ) i j)
          1 c30rTod5TruePhysicalLogSquareWeight) ∧
      (∀i:Ix3,actualOuterAllCartesianWeightedRates
        (fun x=>graphDir (endUnitAxis i) (fun y=>Real.log (Λ y)) x-
          graphDir (endUnitAxis i) (fun y=>Real.log ‖y‖) x)
          2 c30rTod5TruePhysicalLogSquareWeight) ∧
      (∀i j,actualOuterAllCartesianWeightedRates (fun x=>(Λ x)^2*W x i*W x j)
         2 c30rTod5TruePhysicalLogSquareWeight) ∧
      actualOuterAllCartesianWeightedRates χ 0 actualOuterPureWeight ∧
      actualOuterAllCartesianWeightedRates (fun x=>χ x-D.sameADMMass^2) 1 c30rTod5TruePhysicalLogSquareWeight:=by
  letI:=H.actualOrbitChartedSpace
  intro κ met N u F Z ψ U f Λ γ θ s W h ss ce ci hs hp unit orth np nslot us W2 χ
  obtain ⟨J,J₀,rank⟩:=c30rTod5_the_actual_one_original_harmonic_metric_has_the_exact_rank_one_graph_read_with_the_same_cartesian_height
    D mp σ sec C φ P K Ef X db b η book R₀ k mark cut vInf ss ce ci hs hp unit orth np nslot
  obtain ⟨Jc,Jc1,δ,δp,B,B0,ΛS,χS,χp,χ0,χ1⟩:=
    c30rTod5_the_original_ADM_mass_is_the_actual_leading_cylindrical_optical_radius_of_its_same_harmonic_chart D mp
  obtain ⟨Jg,_,_,_,gS,_,sS,tS,_⟩:=
    c30rTod5_the_same_unscaled_adm_fields_pay_their_true_four_weighted_annular_coefficients_and_positive_floors D mp
  let R:=max J (max Jc (max Jg Rheight))
  let E:=restActualExteriorOpen R
  have jr:J≤R:=le_max_left _ _
  have jc:Jc≤R:=(le_max_left _ _).trans (le_max_right _ _)
  have jg:Jg≤R:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have jh:Rheight≤R:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have R1:1≤R:=Jc1.trans jc
  have sub(J':ℝ)(HJ:J'≤R):E⊆restActualExteriorOpen J':=by
    intro x hx
    change R<‖x‖ at hx
    change J'<‖x‖
    exact HJ.trans_lt hx
  have pS(i:Ix3):ContDiffOn ℝ ∞ (fun x=>normCutSpatialPartial u x i) E:=
    (show ContDiffOn ℝ ∞ (actualGraphIteratedAxisDerivative [i] u) (restActualExteriorOpen Rheight) from
      actualGraph_same_smooth_height_words_regular _ (rest_actual_exterior_isOpen Rheight) u us [i]).mono (sub Rheight jh)
  have wS(i:Ix3):ContDiffOn ℝ ∞ (fun x=>W x i) E:=(sS.1.mono (sub Jg jg)).mul
    ((pS i).add ((tS i).1.mono (sub Jg jg)))
  have g2(i j:Ix3):actualOuterAllCartesianWeightedRates (fun x=>γ x i j-(1:Matrix Ix3 Ix3 ℝ) i j) 2 actualOuterLogWeight:=by
    have g:=actualOuter_same_original_harmonic_orbit_metric_flat_defect_has_all_log_words D.critical D.cutDomain i j
    have eq:originalRestFlatMetric i.succ j.succ=(1:Matrix Ix3 Ix3 ℝ) i j:=by
      fin_cases i <;> fin_cases j <;> norm_num [originalRestFlatMetric,Matrix.one_apply,Matrix.diagonal_apply]
    rw [eq] at g
    exact g
  have cp(x:SpaceModel)(hx:R<‖x‖):0<Λ x ∧ δ≤χ x ∧ χ x≤B:=χp x (jc.trans_lt hx)
  have grams:=c30rTod5_the_true_horizontal_optical_rank_one_Gram_owns_both_full_original_ADM_metric_asymptotics
    γ h Λ χ W R δ B D.sameADMMass R1 δp B0 (χS.mono (sub Jc jc)) χ0 χ1 cp
    (fun _ _=>rfl) (fun i j=>(gS i j).1.mono (sub Jg jg)) g2 (fun i=>⟨wS i,W2 i⟩)
    (fun x hx=>rank x (jr.trans_lt hx))
  have clock:=c30rTod5_the_same_physical_optical_radius_pays_its_exact_logarithmic_radial_conormal_with_all_cartesian_words
    Λ χ R δ B D.sameADMMass R1 δp B0 (ΛS.mono (sub Jc jc)) (χS.mono (sub Jc jc))
    cp (fun _ _=>rfl) χ0 χ1
  exact ⟨R,J₀.trans jr,R1,grams.1,grams.2.1,clock,grams.2.2,χ0,χ1⟩

#print axioms c30rTod5_the_same_final_original_graph_pays_both_physical_outer_Gram_errors_and_the_actual_radial_logarithmic_error
end
end EMClassification.Tod4
