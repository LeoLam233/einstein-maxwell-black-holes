import C30RSeatSpin.OriginalPhysicalTheWholeSameAttachedMeasuredBoundaryRetainsItsSphereShapeBothPhysicalReflectionsAndOriginalLapseTraceR2
import C30RSeatSpin.OriginalPhysicalTheSameOriginalGaussRosterProducesItsOwnActualAttachedFiniteBoundaryMetricAndSignedCutoffR2
import C30RTod6TheActualFiniteFaceInItsOneMarkedGaussCrossingHasFourNormalMaxwellVectorsNormalCurvatureAndBothStationaryShiftsTangent
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Matrix Tod4 SpinEnd SpinClifford RestHarmonic Recovery ChartCovariance
  StationaryRicci StationaryTransform PairedGeometry SpinWeak SwitchedFlux
open Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin Tod3.SpinEnd.C30RSeatSpin EMClassification.C30RSeatEnds EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "ax" => EMClassification.Tod3.C30RSeatFlux.originalCylinderAxisCL
variable {M S I X Z:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace X][ChartedSpace V X][TopologicalSpace Z]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
def C30RTod6TheSameAttachedFiniteSeamHasItsOriginalSphereMetricsAndAllItsNormalAndTangentFields
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (θ:ℝ)(w:Q→ℝ)
    (Y:I→Type*)[∀i,TopologicalSpace (Y i)](ch:∀i,ChartedSpace Ω (Y i))(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (U:Set X)[Nonempty U](D:ActualPhysicalSphericalSeamNormalCover X I U)(ρ:X≃ₜX)(r:X→ℝ)(pr:X→Z)(old:Q→Z)(V₀:I→Set Z)
    (B:C30RTod2TheActualFullFiniteCrossingAtlas N Qe θ w Y ch e T U D.originalOpen ρ r pr old V₀)
    (A:ActualSpatialMetricAtlas X)
    (η:(m:M)→TVec m):Prop:=
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let lapse:=fun q=> -met (κ q) (η (κ q)) (N.a⁻¹ • H.T (κ q))
    (∀i,Nonempty ({x:X|x∈B.rooms i ∧ r x=0}≃ₜActualEndUnitSphere)) ∧
    (∀x,r x=0→∃! i,x∈B.rooms i) ∧ (∀x,ρ x=x↔r x=0) ∧
    ∀i x,x∈B.rooms i→ r x=0→
      ∃m:Σ j,↥(T.marks j),m.1=i ∧ x∈(B.K m).chart.source ∧
        A.chart x=(B.K m).chart ∧ A.metric x=(B.K m).gram ∧
        A.chart x x 0=0 ∧
        C30RTod2ActualFixedFaceHasItsOwnGeodesicAndNormalGram (A.metric x) (A.chart x x) ∧
        let R:=T.writers m.1 m.2.val
        let k₀:=actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U D.originalOpen B.π (A.chart x)
        actualGraphFaceMetricPull R.parameterZero=R.parameterZero ∧
        (∃ Gb:Cov2,(∀i j,ContDiffOn ℝ ∞ (fun z=>Gb z i j) R.ambient) ∧
          (∀z∈R.ambient,actualGraphFaceMetricPull Gb z=Gb z) ∧
          ∀z∈k₀.target,
            let j:=actualStationaryGraphWrittenInclusion R.roof
            (∀u v,chartB Gb (j z) u v=(c30rGlobalL Qe 0 (κ (k₀.symm z)))^(2/3:ℝ)*
              chartB R.parameterZero (j z) u v) ∧
            actualStationaryGraphWrittenMetric Gb R.roof z=A.metric x z) ∧
         (∃(W:Set V)(n:V→ℝ),IsOpen W ∧ A.chart x x∈W ∧ W⊆(A.chart x).target ∧
           ContDiffOn ℝ ∞ n W ∧ n (A.chart x x)=0 ∧ ∀z∈W∩k₀.target,n z=lapse (k₀.symm z)) ∧
         let z:=A.chart x x
         let j:=actualStationaryGraphWrittenInclusion R.roof
         let U₁:=c30rTod2FiniteInwardAmbientGraphErnst N R.rawGram R.time R.electric R.magnetic R.twist j
         let φ:=Complex.mk (Real.cos θ) (Real.sin θ)*knActualSmoothFiniteFaceCharge N.a⁻¹ (R.electric (j z)) (R.magnetic (j z))
         C30RTod6TheFourHorizontalVectorsAndBothShiftsHaveTheirOriginalFiniteBoundaryDirections
           (R.rawGram (j z)) (N.a⁻¹ • R.time (j z)) (fderiv ℝ j z) (fun i=>R.rawForms i (j z)) N.a⁻¹ θ
           (R.electric (j z)) (R.magnetic (j z)) (U₁ z) φ (A.metric x z)

universe uY
variable {J:Type*}
def C30RTod6TheLiteralFiniteRosterHasOneOriginalAttachedGaussAtlasWithAllItsActualBoundaryData
    [Fintype J]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (Y:J→Type uY)[∀j,TopologicalSpace (Y j)]
    (ch:∀j,ChartedSpace Ω (Y j))(e:∀j,OpenPartialHomeomorph Q (ℝ×Y j))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (angle:∀j,Y j≃ₜActualEndUnitSphere)(B:ActualSpatialMetricAtlas Q)(η:(m:M)→TVec m):Prop:=
  let L:=fun j=>Real.exp (-(T.W j).lower)
  let charts:=fun j=>c30rTod2TheTrueRegularPositiveProductOfItsOwnCofinalLogCollar (T.W j)
  let D:=theSameActualRegularFiniteFaceAttachment (fun j=>(T.W j).U) L charts T.disjointRooms
  let V₀:=fun j=>range (D.collar j)
  let room(j:J):V₀ j≃ₜY j×Ico (0:ℝ) (L j):=(D.collar_openEmbedding j).isEmbedding.toHomeomorph.symm
  let original(j:J):V₀ j≃ₜActualEndUnitSphere×Ico (0:ℝ) (L j):=
    (room j).trans ((angle j).prodCongr (Homeomorph.refl _))
  let b:=actualSpinOriginalFiniteCompactBoundaryHeight V₀ L T.a original
  let X:=ActualSpinCompactHeightDouble b
  let r:=actualSpinSignedCompactHeightDouble b
  let ρ:=actualSpinTrueCompactHeightDoubleReflection b
  let U:Set X:={x|0<r x}
  let Uo:IsOpen U:=isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  let project:=actualSpinProjectCompactHeightDouble b

  ∃(J₀:C30RTod2TheActualFullFiniteCrossingAtlas N Qe θ w Y ch e T U Uo ρ r project D.old V₀)
    (A:ActualSpatialMetricAtlas X),
    letI : ChartedSpace V X := A.actualSamePhysicalChartedSpace
    letI : Nonempty U := J₀.positivePoints
    ∃ Dface:ActualPhysicalSphericalSeamNormalCover X J U,
      IsManifold CutModel ∞ X ∧
      Dface.O=J₀.rooms ∧ (∀i x,Dface.t i x=8*r x) ∧ ContMDiff CutModel RModel ∞ Dface.signed ∧
      (∀x,Dface.signed (ρ x)= -Dface.signed x) ∧ (∀x,Dface.signed x=0↔x∉U ∧ ρ x∉U) ∧
      (∀p:U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo J₀.π B p) ∧
      (∀p:U,A.metric p.val=B.metric (J₀.π p)) ∧
      ActualNativeSpatialIsometry A ρ ∧
      (∀p z,z∈(A.chart p).target→(∀i j,A.metric p z i j=A.metric p z j i) ∧
        ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v) ∧
      (∀x,x∉U→ρ x∉U→∃j,x∈(J₀.K j).chart.source ∧ A.chart x=(J₀.K j).chart ∧ A.metric x=(J₀.K j).gram) ∧
      (∀j,ContMDiffOn CutModel NativeSpaceModel ∞ (J₀.K j).chart (J₀.K j).chart.source ∧
        ContMDiffOn NativeSpaceModel CutModel ∞ (J₀.K j).chart.symm (J₀.K j).chart.target) ∧
      C30RTod6TheSameAttachedFiniteSeamHasItsOriginalSphereMetricsAndAllItsNormalAndTangentFields N Qe θ w Y ch e T U Dface ρ r project D.old V₀ J₀ A η

set_option maxRecDepth 12500 in
set_option maxHeartbeats 0 in
theorem c30rTod6_every_positive_label_of_this_one_attached_original_Gauss_atlas_keeps_its_actual_sphere_its_reflections_its_zero_lapse_and_its_true_normal_and_tangent_fields
    [Fintype J]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (Y:J→Type uY)[∀j,TopologicalSpace (Y j)]
    (ch:∀j,ChartedSpace Ω (Y j))(e:∀j,OpenPartialHomeomorph Q (ℝ×Y j))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (angle:∀j,Y j≃ₜActualEndUnitSphere)(B:ActualSpatialMetricAtlas Q)
    (attachment:C30RTod2ActualFiniteAttachmentOfTheSameOriginalGaussBookKeepsItsActualMetricAndSignedCutoff N Qe θ w Y ch e T angle B)
    (unit:N.a=1)(ea:N.electric=Qe.a)(eb:N.magnetic=Qe.b)(et:N.twist=Qe.ψ)
    (gap:∀z∈H.outside,c30rOriginalF H z<1)(η:(m:M)→TVec m)(slot:Q→ActualPairSlot):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let lapse:=fun q=> -met (κ q) (η (κ q)) (N.a⁻¹ • H.T (κ q))
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    (∀q,met (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q v,met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) →
    (∀q,(slot q).n=lapse q ∧ (slot q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ q).re ∧ 0<lapse q) →
    C30RTod6TheLiteralFiniteRosterHasOneOriginalAttachedGaussAtlasWithAllItsActualBoundaryData N Qe θ w Y ch e T angle B η:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ κ met lapse sec ss normal orth read
  let L:=fun j=>Real.exp (-(T.W j).lower)
  let charts:=fun j=>c30rTod2TheTrueRegularPositiveProductOfItsOwnCofinalLogCollar (T.W j)
  let D:=theSameActualRegularFiniteFaceAttachment (fun j=>(T.W j).U) L charts T.disjointRooms
  let V₀:=fun j=>range (D.collar j)
  let room(j:J):V₀ j≃ₜY j×Ico (0:ℝ) (L j):=(D.collar_openEmbedding j).isEmbedding.toHomeomorph.symm
  let original(j:J):V₀ j≃ₜActualEndUnitSphere×Ico (0:ℝ) (L j):=
    (room j).trans ((angle j).prodCongr (Homeomorph.refl _))
  let b:=actualSpinOriginalFiniteCompactBoundaryHeight V₀ L T.a original
  let X:=ActualSpinCompactHeightDouble b
  let r:=actualSpinSignedCompactHeightDouble b
  let ρ:=actualSpinTrueCompactHeightDoubleReflection b
  let U:Set X:={x|0<r x}
  let Uo:IsOpen U:=isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  let project:=actualSpinProjectCompactHeightDouble b
  obtain ⟨J₀,A,Dface,HX,faces,time,sm,odd,nz,hp,hm,iso,sy,chosen,Ksm⟩:=attachment
  letI:Nonempty U:=J₀.positivePoints
  letI:ChartedSpace V X:=A.actualSamePhysicalChartedSpace
  letI:IsManifold CutModel ∞ X:=HX
  refine ⟨J₀,A,Dface,HX,faces,time,sm,odd,nz,hp,hm,iso,sy,chosen,Ksm,?_⟩
  have flip(x:X):r (ρ x)= -r x:=rfl
  have fix(x:X)(h:r x=0):ρ x=x:=Subtype.ext (Prod.ext rfl (show -r x=r x by rw [h,neg_zero]))
  obtain ⟨spheres,unq,fixed,each⟩:=
    c30rTod2_all_the_same_original_measured_finite_boundary_spheres_have_their_actual_geodesic_metric_and_both_reflections_and_their_original_zero_lapse
      N Qe unit ea eb et θ w gap Y ch e T U Dface ρ r project D.old V₀ J₀ A faces time rfl flip fix chosen angle η slot sec ss normal orth read
  refine ⟨spheres,unq,fixed,?_⟩
  intro i x xi zero
  obtain ⟨m,mi,xm,cm,gm,zx,geodesic,sharp,base,flat⟩:=each i x xi zero
  let K:=J₀.K m
  have book:=J₀.actual m
  obtain ⟨_,_,_,_,Ks,_,_,Kr,_,_,_,_,_,_,_,_,_,_⟩:=J₀.actual m
  have rCoord(z:X)(hz:z∈K.chart.source):(K.chart z) 0=2*T.a m.1*r z:=by
    obtain ⟨t,_⟩:=(Ks z).mp hz
    have e₁:=congrArg Prod.fst (Kr ⟨z,t⟩)
    change K.chart z 0=2*T.a m.1*(J₀.J m.1 ⟨z,t⟩).2.val at e₁
    rw [J₀.radial] at e₁
    exact e₁
  let d:= 4/T.a m.1
  have dp:0<d:=div_pos (by norm_num) (T.ap m.1)
  have written(z:V)(hz:z∈(A.chart x).target):
      (A.chart x).symm z∈Dface.O m.1 ∧ Dface.t m.1 ((A.chart x).symm z)=d*z 0:=by
    rw [cm] at hz ⊢
    let y:=K.chart.symm z
    have yp:y∈K.chart.source:=K.chart.map_target hz
    have kr:r y*(2*T.a m.1)=z 0:=by
      rw [mul_comm,←rCoord y yp,K.chart.right_inv hz]
    refine ⟨faces.symm ▸ ((Ks y).mp yp).choose,?_⟩
    rw [time]
    change 8*r y=(4/T.a m.1)*z 0
    rw [←kr]
    field_simp [(T.ap m.1).ne'] <;> ring
  refine ⟨m,mi,xm,cm,gm,zx,geodesic,sharp,base,flat,?_⟩
  exact c30rTod6_the_actual_signed_Gauss_face_of_this_same_physical_finite_end_reads_the_four_Maxwell_normals_and_the_curvature_normal_and_both_tangent_stationary_shifts
    N Qe θ unit ea eb et gap w (ch m.1) (T.reg m.1) (T.c m.1) (T.a m.1) m.2.val (T.writers m.1 m.2.val)
    Dface J₀.π ρ (J₀.rooms m.1) (J₀.J m.1) (J₀.angle m) K book A x m.1 d dp cm gm zx written η slot sec ss normal orth read
end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod6_every_positive_label_of_this_one_attached_original_Gauss_atlas_keeps_its_actual_sphere_its_reflections_its_zero_lapse_and_its_true_normal_and_tangent_fields
