import C30RTod5TheSameFinalOriginalHarmonicHeightPaysItsTrueFlatSourceAndItsOwnNewtonAsymptoticR2
import C30RSeatSpin.OriginalPhysicalTheActualUncutGraphSuppliesItsOnlyAmbientDiracNormalValuesAndItsLiteralHarmonicHeightR4
import C30RSeatSpin.OriginalPhysicalTheActualFinalHarmonicEndPaysEveryMeasuredDiracPriceOnItsOneNativeOriginalSpinAndGaussBookR2

/-! The measured original far end needs no supplied height asymptotics.
The native zero equation produces one height limit, and the identical
uncut graph and physical Gauss/Spin book receive its resulting five
outer Dirac estimates. The original selected harmonic restriction is
used, together with the actual same normal at every section event. -/
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix MeasureTheory
open Tod3.RestHarmonic Tod3.RestNewton Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinEnd Tod3.SpinRegularization Tod3.PairedGeometry Tod3.Recovery Tod3.SwitchedFlux
open EMClassification.PairedFlux EMClassification.Tod3.SpinEnd.C30RSeatSpin EMClassification.Tod3.C30RSeatFlux
open scoped Topology Manifold ContDiff ENNReal
noncomputable section
set_option autoImplicit false

local notation "E₄" => SpaceTimeModel
local notation "V₃" => SpaceModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E₄ M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

def C30RTod2TrueWrittenOuterDiracPreliminaryPrices (v:V₃→ℝ)(S R A:ℝ):Prop:=
    ContDiffOn ℝ ∞ v {x:V₃|S<‖x‖} ∧ RestActualExteriorFirstJetRate v (1/2:ℝ) ∧
      ∀y:V₃,R<‖y‖→
        |graphCoreLaplacian v y|≤A*((1+Real.log ‖y‖)^4*‖y‖^(-(7/2):ℝ)) ∧
        ∀i j:Ix3,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) v) y|≤A*‖y‖^(-(5/2:ℝ)+1/24)

theorem c30rTod2_the_same_uncut_zero_graph_pays_its_actual_preliminary_Dirac_jets_in_its_literal_original_harmonic_restriction
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(mp:0<N.sameADMMass)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q V₃)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e r)
    (eOld:OpenPartialHomeomorph Q V₃)(literal:(eOld.symm:V₃→Q)=(k.symm:V₃→Q))
    (w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1):
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    ContMDiff CutModel RModel ∞ w →
    (∀q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H w q)) →
    ∃ vInf S R A:ℝ,0≤A ∧
      C30RTod2TrueWrittenOuterDiracPreliminaryPrices
        (fun y=>(N.a⁻¹)⁻¹*(N.product.symm (σ (eOld.symm y))).1-vInf) S R A := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro σ ws law
  obtain ⟨vInf,first,S,R,A,S1,SR,A0,cv,price,_newton⟩:=
    c30rTod5_the_actual_final_uncut_physical_graph_pays_its_own_flat_source_and_Newton_profile_in_the_same_original_harmonic_chart
      N Qe unit mp qa qb qψ k e r AF w gap ws law
  let v:V₃→ℝ:=fun y=>w (k.symm y)-vInf
  have same:(fun y=>(N.a⁻¹)⁻¹*(N.product.symm (σ (eOld.symm y))).1-vInf)=v:=
    c30rTod2_the_literally_restricted_original_harmonic_writer_reads_the_same_final_height_used_in_both_Dirac_branches
      N unit w k eOld literal vInf
  refine ⟨vInf,S,2*R,A,A0,?_⟩
  rw [same]
  refine ⟨cv,first,?_⟩
  intro y hy
  have base:=price y hy
  have R1:1<R:=S1.trans_lt SR
  have yn1:1≤‖y‖:=by linarith only [R1,hy]
  refine ⟨base.1,?_⟩
  intro i j
  have h:|actualGraphAxisDerivative j (graphDir (endUnitAxis i) v) y|≤A*‖y‖^(-(5/2):ℝ):=by
    first
    | exact base.2 i j
    | exact base.2 j i
    | simpa only [graphCoreHessian] using base.2 i j
    | simpa only [graphCoreHessian] using base.2 j i
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le yn1 (by norm_num)) A0)

theorem c30rTod2_the_given_original_native_Gauss_and_Spin_book_of_the_same_uncut_graph_pays_its_five_measured_outer_Dirac_estimates
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(mp:0<N.sameADMMass)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q V₃)(outer:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k outer r)
    (eOld:OpenPartialHomeomorph Q V₃)(literal:(eOld.symm:V₃→Q)=(k.symm:V₃→Q))
    (domain:eOld.target={y:V₃|r<‖y‖})(rad:N.productRadius≤r)
    (cut:∀y∈eOld.target,(N.product (0,eOld.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ y))
    (w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    [MeasurableSpace Q][BorelSpace Q][Nonempty Q][SecondCountableTopology Q]
    (C:ActualSpatialMetricAtlas Q)(F:ActualC30RMarkedSpinLift C)(p:Q)(θ:ℝ)
    {t R₀:Q→ℝ}{E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t R₀ E Z)(K:Q→M3)
    (view:C.chart p=eOld∨C.chart p=knActualReflectedPhysicalOrbitChart eOld)
    (U:Set Q)(Uo:IsOpen U)(Uold:U⊆eOld.source)
    (d:Q→ℝ)(depth:∀q∈U,d q=Real.log ‖eOld q‖):
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let ν:=c30rTod5SamePhysicalCanonicalFinalNormal N Qe w
    let lap:=fun q=> -(met (κ q) (ν q) (N.a⁻¹ • H.T (κ q)))
    ContMDiff CutModel RModel ∞ w →
    (∀q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H w q)) →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,H.actualOrbitProjection (σ q)=q) →
    (∀q,(G.S q).n=lap q) →
    (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H N σ C θ q
      (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    ContMDiffOn CutModel NativeSpaceModel ∞ eOld eOld.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q y,y∈(C.chart q).target→∀i j,C.metric q y i j=C.metric q y j i) →
    (∀q y,y∈(C.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q y) v) →
    (∃vInf S R A:ℝ,0≤A ∧ C30RTod2TrueWrittenOuterDiracPreliminaryPrices
      (fun y=>(N.a⁻¹)⁻¹*(N.product.symm (σ (eOld.symm y))).1-vInf) S R A) ∧
    (∃ T V Grad Emax Zmax Smax:ℝ,0≤V ∧
      (∀s≥T,C.volume {q | q∈U ∧ d q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
      ∀q∈U,T≤d q→
        let z:=F.nativeScalarGradient q (d ∘ (C.chart q).symm) (C.chart q q)
        EMClassification.Tod3.SpinClifford.dot z z≤Grad ∧ |E.pairing d q|≤Emax ∧ |Z.pairing d q|≤Zmax ∧
          |actualNativeFullScalarCurvature (C.metric q) (C.chart q q)|≤Smax):=by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro σ κ met ν lap ws law σs sec ns book kc ki cc ci syn pd
  have paid:∃vInf S R A:ℝ,0≤A ∧ C30RTod2TrueWrittenOuterDiracPreliminaryPrices
      (fun y=>(N.a⁻¹)⁻¹*(N.product.symm (σ (eOld.symm y))).1-vInf) S R A :=
    c30rTod2_the_same_uncut_zero_graph_pays_its_actual_preliminary_Dirac_jets_in_its_literal_original_harmonic_restriction
      N Qe unit mp qa qb qψ k outer r AF eOld literal w gap ws law
  refine ⟨paid,?_⟩
  obtain ⟨vInf,S,R,A,Ap,smooth,first,bound⟩:=paid
  obtain ⟨η,same,un,ort,_read,np⟩:=
    c30rTod2_both_original_Dirac_branches_read_the_same_physical_zero_graph_normal_in_the_ambient_tensor
      N Qe unit qa qb qψ w gap ws law
  have Ns(q:Q):(G.S q).n= -(met (κ q) (η (κ q)) (N.a⁻¹ • H.T (κ q))):=by
    rw [same q]
    exact ns q
  exact the_same_actual_final_harmonic_ADM_end_owns_all_five_measured_Dirac_prices_without_an_independent_scalar_or_field_estimate
    H N mp σ sec C F p θ G K η book eOld view domain rad cut U Uo Uold d depth
    vInf S R A Ap 4 kc ki σs cc ci syn pd un ort np Ns smooth first bound

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_uncut_zero_graph_pays_its_actual_preliminary_Dirac_jets_in_its_literal_original_harmonic_restriction
#print axioms EMClassification.Tod4.c30rTod2_the_given_original_native_Gauss_and_Spin_book_of_the_same_uncut_graph_pays_its_five_measured_outer_Dirac_estimates
