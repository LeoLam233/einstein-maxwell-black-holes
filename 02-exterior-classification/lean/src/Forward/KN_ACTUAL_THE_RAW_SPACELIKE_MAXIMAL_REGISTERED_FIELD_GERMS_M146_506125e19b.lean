import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_GENUINE_MAXIMAL_HORIZONTAL_SECTION_ROOM_OF_THE_ORIGINAL_SPACETIME_PAYS_EVERY_POINTWISE_DATUM_OF_THE_UNREFLECTE_HD3167B3611_M142
import TOD2_FORWARD_KN_ACTUAL_THE_SELECTED_PHYSICAL_DIRAC_BOOK_CAN_RETAIN_ITS_TRUE_NORMAL_TETRAD_BOTH_MARKED_MAXWELL_FIELDS_SHIFT_CURVATURE_AND_IMAGINARY_POTENTIAL_IN_ITS_OWN_ORIGINAL_ROOM_RAW_M116
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
local notation "E" => SpaceTimeModel

/-- Concrete source-owned data for one actual section point. All three incoming
quantities are values of named geometric fields; the corrected K is kept for
the first-order Killing derivatives rather than inferred from its norm. -/
structure KnActualPairedDiracSectionPoint (h:M3) (e z:V3) (de dz R p N:ℝ) where
  S : ActualPairSlot
  Ef : V3
  X : V3
  db : V3
  b : ℝ
  divE : ℝ
  divc : ℝ
  K : M3
  oldPotential : S.p=p
  oldLapse : S.n=N
  electric : e=(actualSpinFrame h).mulVec (EStar S Ef b)
  rotation : z=(actualSpinFrame h).mulVec (cross3 X S.c)
  mix : sq3 X+b^2=S.W₀
  dbExact : db=(-S.n) • S.magnetic-cross3 X Ef
  divExact : divE=dot3 S.c db
  divCurvatureZero : divc=0
  electricStarDiv : de=divE-(dot3 db S.c+b*divc)/2
  gauss : halfScalarCurvature S Ef X b dz=R/2
  Ksym : ∀i j,K i j=K j i
  Ktrace : (∑i:Ix3,K i i)=0
  Ksq : matrixSq K=S.K₂

theorem kn_actual_the_true_original_stationary_Ernst_room_produces_the_entire_native_paired_Dirac_point_with_the_actual_incoming_metric_and_both_actual_vector_germs_and_Ricci_and_Killing_shape_derivatives
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀y∈Ω,0<1+g y 0 0) (x:SpaceModel) (hx:restTimeWrittenSlice 0 x∈Ω)
    (he:SpatialCov2) (e z:SpaceModel→Tangent) (de dz R:ℝ):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W t
    let F₁:=readRealTwo (registeredAngleFirst U Φ F H W t)
    let Z:=registeredAngleSecond U H W t
    let F₂:=readRealTwo Z
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let σ:=restTimeWrittenSlice 0
    let y:=σ x
    let h:SpatialCov2:=fun q=>restMassPhysicalSpatialBlock G (σ q)
    let N:=restMassTrueGraphLapse G y
    let m:=(1+g y 0 0)/(2*D y)
    let E₂:=fun q=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h q) (fun i j:Ix3=>readImagTwo Z (σ q) i.succ j.succ)
    let c:=fun q=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h q) (C (σ q))
    let b:=fun q=>(knActualOriginalReducedSecondPotential Er (σ q)).im
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let Ef:=actualPairElectricWritten F₂ y J
    let X₀:=actualRecoveryTrueProductShift G y
    let v:=L⁻¹ *ᵥ X₀.ofLp
    let db:=L.transpose *ᵥ actualNativeScalarAxisDifferential b x
    let Ec:=fun q=>E₂ q-(b q/2) • c q
    let Zc:=fun q=>(h q)⁻¹ *ᵥ (C (σ q) *ᵥ (actualRecoveryTrueProductShift G (σ q)).ofLp)
    let Kr:=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J y
    let pot:=fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re
    (∀q,σ q∈Ω → ∀u:Tangent,u≠0→0<spinPhysicalQuadratic (h q) u) → N≤m →
    Matrix.trace ((h x)⁻¹*knActualNativeOriginalSliceCoordinateShape G y)=0 →
    he=ᶠ[𝓝 x]h → e=ᶠ[𝓝 x]Ec → z=ᶠ[𝓝 x]Zc →
    de=actualHorizontalIntrinsicDivergence h Ec x →
    dz=actualHorizontalIntrinsicDivergence h Zc x →
    R=actualNativeFullScalarCurvature h x →
    ∃Q:KnActualPairedDiracSectionPoint (he x) (e x) (z x) de dz R (pot y) N,
      KnActualAllPhysicalDiracRowsInTheSameTrueOriginalSource Q.S Q.K Q.Ef Q.X Q.db Q.b m G F₁ F₂ C (knActualOriginalReducedSecondPotential Er) y ∧
      Q.K=Kr ∧ Q.Ef=Ef ∧ Q.X=v ∧ Q.b=b x ∧ Q.db=db ∧ Q.S.E₁=actualPairElectricWritten F₁ y J ∧
      ContDiffAt ℝ ∞ (pot∘σ) x ∧ ContDiffAt ℝ ∞ ((restMassTrueGraphLapse G)∘σ) x ∧
      actualNativeFrameD he (pot∘σ) x=Q.S.n • Q.Ef-cross3 Q.X Q.S.magnetic ∧
      actualNativeFrameD he ((restMassTrueGraphLapse G)∘σ) x=
        Q.S.p • Q.Ef-matrixAt Q.K Q.X-Q.b • Q.S.magnetic-pRaw Q.S.a Q.S.j Q.S.E₁ Q.S.B₁-(Q.S.n/2) • cross3 Q.X Q.S.c:=by
  intro U t D w W G F₁ Z F₂ C σ y h N m E₂ c b J L Ef X₀ v db Ec Zc Kr pot hp contact maximal mh ee zz ed zd r
  obtain ⟨S,se,sB₁,sB₂,sc,m₀,n₀,p₀,ks,sy,tr,ef,zf,mix,dbx,dea,dca,es,ga,ps,ns,dp,dn⟩:=
    kn_actual_at_every_native_chart_center_of_the_actual_maximal_horizontal_section_the_entire_original_pointwise_Dirac_Gauss_book_and_its_three_dimensional_Killing_derivatives_are_produced_from_the_one_raw_Ernst_room_and_original_contact_bound Ω g Er Φ F H P safe x hx hp contact maximal
  have frame:L=actualSpinFrame (he x):=by
    rw [mh.self_of_nhds]
    ext i j
    rfl
  let Q:KnActualPairedDiracSectionPoint (he x) (e x) (z x) de dz R (pot y) N:=
    { S:=S,Ef:=Ef,X:=v,db:=db,b:=b x,divE:=actualHorizontalIntrinsicDivergence h E₂ x,
      divc:=actualHorizontalIntrinsicDivergence h c x,K:=Kr,oldPotential:=p₀,oldLapse:=n₀,
      electric:=ee.self_of_nhds.trans (ef.symm.trans (congrArg (fun B:SpinRealMatrix=>B *ᵥ EStar S Ef (b x)) frame)),
      rotation:=zz.self_of_nhds.trans (zf.symm.trans (congrArg (fun B:SpinRealMatrix=>B *ᵥ cross3 v S.c) frame)),
      mix:=mix,dbExact:=dbx,divExact:=dea,divCurvatureZero:=dca,electricStarDiv:=ed.trans es,
      gauss:=by rw [zd,r];exact ga,
      Ksym:=sy,Ktrace:=tr,Ksq:=ks.symm }
  have grad(F:SpaceModel→ℝ):actualNativeFrameD he F x=actualNativeFrameD h F x:=by
    simp only [actualNativeFrameD,actualNativeFrameCovector,mh.self_of_nhds]
  have gs:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have syG:(G y).transpose=G y:=actual_registered_metric_symmetry g U W P.gSymm t y
  obtain ⟨_,jpos,eta,axes,nor,_⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G y (gs.2.2 y hx) (gs.2.1 y hx) syG (hp x hx)
  have back:restActualGraphProjection y=x:=rest_actual_graph_projection_slice 0 x
  have physical:KnActualAllPhysicalDiracRowsInTheSameTrueOriginalSource Q.S Q.K Q.Ef Q.X Q.db Q.b m G F₁ F₂ C (knActualOriginalReducedSecondPotential Er) y:=
    ⟨jpos,eta,axes,nor,rfl,Q.Ksq,rfl,rfl,rfl,se,sB₁,sB₂,sc,m₀,(by rw [back])⟩
  exact ⟨Q,physical,rfl,rfl,rfl,rfl,rfl,se,ps,ns,(grad _).trans dp,(grad _).trans dn⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_original_stationary_Ernst_room_produces_the_entire_native_paired_Dirac_point_with_the_actual_incoming_metric_and_both_actual_vector_germs_and_Ricci_and_Killing_shape_derivatives
