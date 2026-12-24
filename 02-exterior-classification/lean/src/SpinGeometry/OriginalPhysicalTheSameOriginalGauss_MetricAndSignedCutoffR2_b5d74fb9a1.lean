import C30RSeatSpin.OriginalPhysicalTheOneActualFiniteAttachmentAndItsOriginalUnboundedLogarithmicEndsProveMeasuredDiracEqualityR7
import C30RSeatSpin.OriginalPhysicalTheSameActuallyAttachedFiniteCrossingBookSuppliesItsOwnSignedBoundaryCutoffBeforeAnyDiracEstimate

/-! The actual finite part of the original measured Dirac construction
can be consumed independently of the AF or remaining unbounded lanes.
The original positive metric, the actual signed attachment, its cutoff
and all real seam readings are retained on its one selected atlas. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Topology TopologicalSpace Matrix MeasureTheory
  Tod4 SpinEnd SpinClifford RestHarmonic RestNewton Recovery ChartCovariance
  StationaryRicci StationaryTransform PairedGeometry SpinWeak SwitchedFlux
open Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin
  Tod3.SpinEnd.C30RSeatSpin EMClassification.C30RSeatEnds EMClassification.PairedFlux
open scoped Topology Manifold ContDiff ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
universe uY
variable {M S J:Type*}
  [TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)


def C30RTod2ActualFiniteAttachmentOfTheSameOriginalGaussBookKeepsItsActualMetricAndSignedCutoff
    [Fintype J]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (Y:J→Type uY)[∀j,TopologicalSpace (Y j)]
    (ch:∀j,ChartedSpace Ω (Y j))(e:∀j,OpenPartialHomeomorph Q (ℝ×Y j))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (angle:∀j,Y j≃ₜActualEndUnitSphere)(B:ActualSpatialMetricAtlas Q):Prop:=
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
        ContMDiffOn NativeSpaceModel CutModel ∞ (J₀.K j).chart.symm (J₀.K j).chart.target)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 11500000 in
theorem c30rTod2_the_same_original_positive_finite_roster_and_gauss_book_produce_one_actual_attached_metric_atlas_and_its_own_measured_signed_cutoff
    [Fintype J][T2Space Q][PreconnectedSpace Q][Nonempty Q][SecondCountableTopology Q]
    [MeasurableSpace Q][BorelSpace Q]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (one:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (θ:ℝ)(w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (Y:J→Type uY)
    [∀j,TopologicalSpace (Y j)][∀j,T2Space (Y j)][∀j,CompactSpace (Y j)][∀j,Nonempty (Y j)]
    (ch:∀j,ChartedSpace Ω (Y j))(e:∀j,OpenPartialHomeomorph Q (ℝ×Y j))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (angle:∀j,Y j≃ₜActualEndUnitSphere)
    (cycles:∀j (z:NativeChain (Y j) 1),nativeDel1 (Y j) z=0→∃v:NativeChain (Y j) 2,nativeDel2 (Y j) v=z)
    (B:ActualSpatialMetricAtlas Q)(o:RestActualSpatialClosedOrientedTwo B)
    (P:RestActualNativeSection B H.outside)(F:ActualC30RMarkedSpinLift B)(p₀:Q)
    (frame:ActualGenuineWholeTailSpinFrame F (B.chart p₀))
    {t R:Q→ℝ}{E₀ Z₀:RestActualSpatialDivergenceField B}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z₀)(G₁:ActualHorizontalPairedFirstGeometry G)
    (sym:∀p y,y∈(B.chart p).target→∀i j,B.metric p y i j=B.metric p y j i)
    (pos:∀p y,y∈(B.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (B.metric p y) v)
    (sf:∀p y,y∈(B.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (G.sigma p) (B.metric p y))
    (conn:∀p,SimplyConnectedSpace (B.chart p).source)
    (oHand:∀p,o.sign p (B.chart p p)=G.sigma p)
    (oU:∀p y,y∈(B.chart p).target→ o.sign p y*o.sign p y=1):
    letI:∀j,ChartedSpace Ω (Y j):=ch
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    (∀j (y:Y j),ContMDiffOn PC PC ∞ (chartAt Ω y) (chartAt Ω y).source) →
    (∀j (y:Y j),ContMDiffOn PC PC ∞ (chartAt Ω y).symm (chartAt Ω y).target) →
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ → P.lift=κ →
    (∀p y,y∈(B.chart p).target→B.metric p y=P.nativeForm met p y) →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (B.chart q) (B.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (B.chart q).symm (B.chart q).target) →
    C30RTod2ActualFiniteAttachmentOfTheSameOriginalGaussBookKeepsItsActualMetricAndSignedCutoff N Qe θ w Y ch e T angle B:=by
  classical
  letI:∀j,ChartedSpace Ω (Y j):=ch
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro σ κ met angF angB sec ss pl written cf cb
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
  obtain ⟨t2,t2X,scX,bc,bn,compact,seamOld⟩:=
    c30rTod2_the_same_actual_regular_attachment_has_its_own_hausdorff_countable_space_and_compact_zero_face
      Y T.W T.disjointRooms angle T.a T.ap T.small
  letI : T2Space D.Space := t2
  letI : T2Space X := t2X
  letI : SecondCountableTopology X := scX
  have ks:ContMDiff CutModel STModel ∞ κ:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  obtain ⟨J₀⟩:=
    c30rTod2_all_the_actual_finite_angular_rooms_build_their_real_signed_crossings_on_one_original_attachment
      N Qe one qa qb qψ θ w gap Y ch e T angle p₀ sec ss ks
  letI : Nonempty U := J₀.positivePoints
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : Nonempty X := ⟨(J₀.π.symm p₀).val⟩
  let mo(j:J):Y j:=Classical.choice inferInstance
  have Vopen(j:J):IsOpen (V₀ j):=(D.collar_openEmbedding j).isOpen_range
  have Vsep:Pairwise (fun i j=>Disjoint (V₀ i) (V₀ j)):=by
    intro i j hi
    exact D.distinct_collar_ranges hi
  obtain ⟨A,Fx,hand,Fhalf,L',hp,hm,iso,_,_,_,frameHalf,negative,handRead,hu,mark,sm,sy,chosen,
    ⟨part⟩,HX,fw,bw,good,null,pre,Ksm,sCal,G',G₁',same⟩:=
    c30rTod2_the_same_actual_attached_finite_crossings_own_their_measured_Gauss_Spin_double_and_all_its_native_chart_directions
      N Qe θ w Y ch e T V₀ Vopen L T.small Vsep original room (fun _ _=>rfl) mo cycles bc bn compact
      project D.old J₀ B o P p₀ F frame G G₁ pl cf cb conn written oU
      (fun p y h=>by rw [oHand p];exact sf p y h) sym pos oHand
  letI : ChartedSpace V X := A.actualSamePhysicalChartedSpace
  letI : IsManifold CutModel ∞ X := HX
  have rcont:Continuous r:=continuous_snd.comp continuous_subtype_val
  have flip(x:X):r (ρ x)= -r x:=rfl
  have invol(x:X):ρ (ρ x)=x:=Subtype.ext (Prod.ext rfl (neg_neg _))
  have fix(x:X)(h:r x=0):ρ x=x:=Subtype.ext (Prod.ext rfl (show -r x=r x by rw [h,neg_zero]))

  obtain ⟨Dface,faces,time,S,odd,nz⟩:=
    c30rTod2_the_exact_same_native_finite_crossings_have_their_actual_signed_cutoff_with_their_original_room_and_radial_slots_before_any_dirac_choice
      N Qe θ w Y ch e T U Uo ρ r project D.old V₀ J₀ Ksm rfl rcont invol flip fix (fun _=>rfl) Vsep angF angB
  exact ⟨J₀,A,Dface,HX,faces,time,S,odd,nz,hp,hm,iso,sy,chosen,Ksm⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_original_positive_finite_roster_and_gauss_book_produce_one_actual_attached_metric_atlas_and_its_own_measured_signed_cutoff
