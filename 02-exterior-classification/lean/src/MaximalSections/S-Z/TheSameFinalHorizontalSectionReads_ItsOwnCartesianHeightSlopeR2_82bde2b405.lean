import _native_ldh_flux_15.C30RSeatFluxOriginalHarmonicGraphFromOneGaussBook
import _native_ldh_flux_15.C30RSeatFluxActualTiltFromTheSameHarmonicGraph
import C30RSeatSpin.OriginalPhysicalTheOneUnscaledHarmonicADMReceiptPaysTheCompleteWeightedOpticalBackgroundSlopeAndShiftR2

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

theorem c30rTod5_the_actual_one_original_harmonic_metric_has_the_exact_rank_one_graph_read_with_the_same_cartesian_height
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
    (vInf:ℝ):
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
    ∃ R≥R₀,∀x:SpaceModel,R<‖x‖→∀i j,(Λ x)^2*h x i j=γ x i j-(Λ x)^2*W x i*W x j:=by
  letI:=H.actualOrbitChartedSpace
  intro κ met N u F Z ψ U f Λ γ θ s W h ss ce ci hs hp unit orth np nslot
  obtain ⟨R,_,Rp,Rc,pos,_,_,_⟩:=
    the_same_unscaled_ordinary_ADM_receipt_supplies_all_weighted_native_words_of_its_original_optical_background_slope_and_orbit_shift H τ D mp
  let J:=max R R₀
  have JR:R≤J:=le_max_left _ _
  have J₀:R₀≤J:=le_max_right _ _
  have JC:D.cutRadius≤J:=Rc.trans JR
  have JP:D.productRadius≤J:=Rp.trans JR
  let tilt:=the_true_final_optical_tilt_is_the_derivative_of_its_own_original_harmonic_height_plus_the_physical_shift
    H D σ sec mark cut J vInf JC JP ss
  refine ⟨J,J₀,fun y hy i j=>?_⟩
  have yk:y∈k.target:=by rw [mark.1];exact J₀.trans_lt hy
  let p:=k.symm y
  have hr:R<‖y‖:=JR.trans_lt hy
  have kpos:=pos y hr
  have lp:0<Λ y:=kpos.2.2
  have hp':(C.chart p p)∈(C.chart p).target:=(C.chart p).map_source (C.memSource p)
  have G:=(the_original_ADM_mark_and_same_final_section_give_the_exact_optical_rank_one_identity_before_any_slope_bound
    H D σ sec C φ mark cut J JC JP y yk hy (P p) (K p) (Ef p) (X p) (db p) (b p) 0 η (book p)
    ss (ce p) (ci p) unit orth np (nslot p) (hs p _ hp') (hp p _ hp') lp).1 i j
  let V:= (-(Λ y)⁻¹) • (fun i:Ix3=>met (κ (k.symm y)) (D.a⁻¹ • H.T (κ (k.symm y)))
    (mfderiv NativeSpaceModel STModel (κ∘k.symm) y (endUnitAxis i)))
  have eqσ:s y=f y/((1+F.metric (Z y) 0 0)*Λ y):=by
    change f y/((1-(-F.metric (Z y) 0 0))*Λ y)=_
    rw [sub_neg_eq_add]
  have Vread:V=s y • (fun i=>normCutSpatialPartial u y i+θ y i):=by
    rw [eqσ]
    exact (tilt.2 y yk hy kpos.2.1.ne' lp).2.2
  change (Λ y)^2*h y i j=γ y i j-(Λ y)^2*V i*V j at G
  rw [Vread] at G
  exact G

#print axioms c30rTod5_the_actual_one_original_harmonic_metric_has_the_exact_rank_one_graph_read_with_the_same_cartesian_height
end
end EMClassification.Tod4
