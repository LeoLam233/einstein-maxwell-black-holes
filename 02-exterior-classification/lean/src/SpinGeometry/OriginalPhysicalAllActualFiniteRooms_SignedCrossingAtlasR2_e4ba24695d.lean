import C30RSeatSpin.OriginalPhysicalOneActualFiniteAttachedAngleReceivesItsExactSignedGaussChartAndPositivePhysicalWriterR2
import C30RSeatSpin.OriginalPhysicalTheActualFiniteRosterHasOnePreAttachmentTableWithItsOwnAnglesAndSmallerRadii
import C30RSeatSpin.OriginalPhysicalTheSameRegularFiniteFaceCrossingsHaveTheirSmoothSeamTransitionFromTheirTwoActualAngularReaders

/-! All signed finite metric rooms come from the actual local writers
over one and the same original attached double. Their compatibility is
decided by the original angular overlaps, not by independently chosen
face identifications. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Matrix TopologicalSpace
open Tod4 SpinEnd SpinClifford Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin Tod3.SpinEnd.C30RSeatSpin EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "ax" => EMClassification.Tod3.C30RSeatFlux.originalCylinderAxisCL

variable {M S I X Z:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S] [TopologicalSpace X] [TopologicalSpace Z]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

def C30RTod2OneRegisteredAttachedFiniteCrossing
    {Y:Type*}[TopologicalSpace Y](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (θ:ℝ)(w:Q→ℝ)(ch:ChartedSpace Ω Y)(reg:OpenPartialHomeomorph Q (ℝ×Y))(c a:ℝ)(y:Y)
    (R:C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient N Qe θ w ch reg c y)
    (U:Set X)(Uo:IsOpen U)[Nonempty U](π:U≃ₜQ)(ρ:X≃ₜX)
    (B:Set X)(J₀:B≃ₜY×Ioo (-(1/2:ℝ)) (1/2))
    (ang:OpenPartialHomeomorph Y Ω)(K:ActualSpinMetricDoubleRoom X):Prop:=
    letI:=ch
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let j:=actualStationaryGraphWrittenInclusion R.roof
    let k:=actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π K.chart
    ang.source=R.k.source∩R.k ⁻¹' (R.angle:Set Ω) ∧ ang.target=(R.angle:Set Ω) ∧
    ContMDiffOn PC PC ∞ ang ang.source ∧ ContMDiffOn PC PC ∞ ang.symm ang.target ∧
    (∀x,x∈K.chart.source↔∃h:x∈B,(J₀ ⟨x,h⟩).1∈ang.source) ∧
    K.chart.target=ax⁻¹' (Ioo (-a) a×ˢang.target) ∧ Convex ℝ K.chart.target ∧
    (∀x:B,ax (K.chart x.val)=(2*a*(J₀ x).2.val,ang (J₀ x).1)) ∧
    (∀x∈K.chart.source,ρ x∈K.chart.source ∧ K.chart (ρ x)=actualGraphFaceReflect (K.chart x)) ∧
    (∀x∈K.chart.source,x∈U↔0<K.chart x 0) ∧
    (∀x∈K.chart.source,K.compatibleAt (K.copy ρ) x) ∧
    (∀z∈K.chart.target,∀i j,K.gram z i j=K.gram z j i) ∧
    (∀z∈K.chart.target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (K.gram z) v) ∧
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target ∧
    (∀z∈k.target,K.gram z=restMassActualNativeSpatialSectionPull (κ∘k.symm) met z) ∧
    (∀z∈K.chart.target,z∈R.spatial) ∧
    (∀z∈k.target,κ (k.symm z)=R.writer (j z) ∧ j z∈R.positiveWedge ∧
      ContMDiffAt STModel STModel ∞ R.writer (j z) ∧
      mfderiv STModel STModel R.writer (j z) (R.time (j z))=H.T (R.writer (j z)) ∧
      ∀u v,R.rawGram (j z) u v=H.g (R.writer (j z))
        (mfderiv STModel STModel R.writer (j z) u) (mfderiv STModel STModel R.writer (j z) v) ∧
        chartB R.parameterZero (j z) u v=c30rGlobalSharpTensor Qe 0 (R.writer (j z))
          (mfderiv STModel STModel R.writer (j z) u) (mfderiv STModel STModel R.writer (j z) v))

structure C30RTod2TheActualFullFiniteCrossingAtlas
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (θ:ℝ)(w:Q→ℝ)(Y:I→Type*)[∀i,TopologicalSpace (Y i)]
    (ch:∀i,ChartedSpace Ω (Y i))(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (U:Set X)(Uo:IsOpen U)(ρ:X≃ₜX)(r:X→ℝ)
    (pr:X→Z)(old:Q→Z)(V₀:I→Set Z) where
  π : U≃ₜQ
  positivePoints : Nonempty U
  projectPositive : ∀q,pr (π.symm q).val=old q
  rooms : I→Set X
  roomOpen : ∀i,IsOpen (rooms i)
  roomCover : ∀x,r x∈Ioo (-(1/2:ℝ)) (1/2)→∃i,x∈rooms i
  roomDisjoint : Pairwise (fun i j=>Disjoint (rooms i) (rooms j))
  J : ∀i,rooms i≃ₜY i×Ioo (-(1/2:ℝ)) (1/2)
  radial : ∀i x,(J i x).2.val=r x.val
  roomMark : ∀i x,x∈rooms i→pr x∈V₀ i
  angle : ∀j:Σ i,↥(T.marks i),OpenPartialHomeomorph (Y j.1) Ω
  K : (Σ i,↥(T.marks i))→ActualSpinMetricDoubleRoom X
  actual : letI : Nonempty U := positivePoints; ∀j:Σ i,↥(T.marks i),C30RTod2OneRegisteredAttachedFiniteCrossing
    N Qe θ w (ch j.1) (T.reg j.1) (T.c j.1) (T.a j.1) j.2.val (T.writers j.1 j.2.val)
    U Uo π ρ (rooms j.1) (J j.1) (angle j) (K j)
  seam : ∀x,x∉U→ρ x∉U→∃j,x∈(K j).chart.source
  overlap : ∀i j x,x∈(K i).chart.source→x∈(K j).chart.source→
    ContDiffAt ℝ ∞ ((K j).chart∘(K i).chart.symm) ((K i).chart x)

set_option maxRecDepth 14000 in
theorem c30rTod2_all_the_actual_finite_angular_rooms_build_their_real_signed_crossings_on_one_original_attachment
    [Fintype I][T2Space Q]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(ea:N.electric=Qe.a)(eb:N.magnetic=Qe.b)(et:N.twist=Qe.ψ)
    (θ:ℝ)(w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (Y:I→Type*)[∀i,TopologicalSpace (Y i)][∀i,T2Space (Y i)]
    (ch:∀i,ChartedSpace Ω (Y i))(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (angular:∀i,Y i≃ₜActualEndUnitSphere)(q₀:Q):
    let L:=fun i=>Real.exp (-(T.W i).lower)
    let charts:=fun i=>c30rTod2TheTrueRegularPositiveProductOfItsOwnCofinalLogCollar (T.W i)
    let D:=theSameActualRegularFiniteFaceAttachment (fun i=>(T.W i).U) L charts T.disjointRooms
    let rooms:=fun i=>range (D.collar i)
    let R₀ (i:I):rooms i≃ₜY i×Ico (0:ℝ) (L i):=(D.collar_openEmbedding i).isEmbedding.toHomeomorph.symm
    let orig (i:I):rooms i≃ₜActualEndUnitSphere×Ico (0:ℝ) (L i):=(R₀ i).trans ((angular i).prodCongr (Homeomorph.refl _))
    let b:=actualSpinOriginalFiniteCompactBoundaryHeight rooms L T.a orig
    let X:=ActualSpinCompactHeightDouble b
    let r:=actualSpinSignedCompactHeightDouble b
    let ρ:=actualSpinTrueCompactHeightDoubleReflection b
    let U:Set X:={x|0<r x}
    let Uo:IsOpen U:=isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    (∀q,H.actualOrbitProjection (σ q)=q) →
    ContMDiff CutModel STModel ∞ σ → ContMDiff CutModel STModel ∞ κ →
    Nonempty (C30RTod2TheActualFullFiniteCrossingAtlas N Qe θ w Y ch e T U Uo ρ r
      (actualSpinProjectCompactHeightDouble b) D.old rooms):=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro L charts D rooms R₀ orig b X r ρ U Uo σ κ sec ss ks
  obtain ⟨π,linked,B,Bo,cover,J,radial,loc,keep,turn⟩:=
    c30rTod2_the_same_actual_regular_finite_collars_attach_the_original_orbit_and_supply_the_whole_reflecting_angular_products
      Y T.W T.disjointRooms angular T.a T.ap T.small
  let pr:=actualSpinProjectCompactHeightDouble b
  letI nonPos:Nonempty U:=⟨π.symm q₀⟩
  let Idx:=Σ i,↥(T.marks i)
  have atRead(i:I)(q:rooms i):D.collar i (R₀ i q)=q.val:=
    congrArg Subtype.val (((D.collar_openEmbedding i).isEmbedding.toHomeomorph).apply_symm_apply q)
  have oldIn(i:I)(q:(T.W i).U):
      D.old q.val=D.collar i (((T.W i).coordinates q).1,
        ⟨Real.exp (-((T.W i).coordinates q).2.val),⟨(Real.exp_pos _).le,
          Real.exp_lt_exp.mpr (neg_lt_neg ((T.W i).coordinates q).2.property)⟩⟩):=by
    have e:=D.collar_on_positive i (D.positive i q)
    have rr:=congrArg Subtype.val ((D.positive i).symm_apply_apply q)
    rw [rr] at e
    exact e.symm
  have side(x:X):x∈U↔0<r x:=Iff.rfl
  have found(j:Idx):∃(angle:OpenPartialHomeomorph (Y j.1) Ω)(K:ActualSpinMetricDoubleRoom X),
      C30RTod2OneRegisteredAttachedFiniteCrossing N Qe θ w (ch j.1) (T.reg j.1) (T.c j.1) (T.a j.1)
        j.2.val (T.writers j.1 j.2.val) U Uo π ρ (B j.1) (J j.1) angle K:=
    c30rTod2_one_actual_finite_attached_angle_has_its_own_unchanged_signed_Gauss_metric_and_positive_original_writer
      N Qe unit ea eb et θ w gap U Uo π (T.W j.1) (T.reg j.1) (T.Wreg j.1) (T.Wregistered j.1)
      pr D.old D.old_openEmbedding.injective linked (B j.1) (Bo j.1) (J j.1) r ρ (keep j.1) (fun x=>turn j.1 x (keep j.1 x))
      (radial j.1) side (T.a j.1) (T.ap j.1)
      ((show T.a j.1≤2*T.a j.1 by linarith only [T.ap j.1]).trans (T.small j.1).le)
      (rooms j.1) (R₀ j.1) (D.collar j.1) (atRead j.1) (loc j.1) (oldIn j.1)
      (ch j.1) (T.c j.1) j.2.val (T.writers j.1 j.2.val) (T.cut j.1 j.2.val j.2.property).le sec ss ks
  choose ang K paid using found
  have roomMark(i:I)(x:X)(hx:x∈B i):pr x∈rooms i:=(loc i ⟨x,hx⟩).choose
  have disjoint:Pairwise (fun i j=>Disjoint (B i) (B j)):=by
    intro i j ne
    exact Set.disjoint_left.mpr (fun x hi hj=>Set.disjoint_left.mp (D.distinct_collar_ranges ne) (roomMark i x hi) (roomMark j x hj))
  have seam(x:X)(notpos:x∉U)(notneg:ρ x∉U):∃j:Idx,x∈(K j).chart.source:=by
    have rz:r x=0:=le_antisymm (le_of_not_gt notpos) (neg_nonpos.mp (le_of_not_gt notneg))
    have small:r x∈Ioo (-(1/2:ℝ)) (1/2):=by rw [rz];norm_num
    obtain ⟨i,xi⟩:=cover x small
    obtain ⟨y,ym,ya⟩:=T.covers i (J i ⟨x,xi⟩).1
    let j:Idx:=⟨i,⟨y,ym⟩⟩
    have taken:=paid j
    have src:(ang j).source=(T.writers i y).k.source∩(T.writers i y).k ⁻¹' ((T.writers i y).angle:Set Ω):=taken.1
    refine ⟨j,(taken.2.2.2.2.1 x).mpr ⟨xi,?_⟩⟩
    rwa [src]
  have overlap(i j:Idx)(x:X)(xi:x∈(K i).chart.source)(xj:x∈(K j).chart.source):
      ContDiffAt ℝ ∞ ((K j).chart∘(K i).chart.symm) ((K i).chart x):=by
    have ei:=paid i
    have ej:=paid j
    have di:(∃h:x∈B i.1,(J i.1 ⟨x,h⟩).1∈(ang i).source):=(ei.2.2.2.2.1 x).mp xi
    have dj:(∃h:x∈B j.1,(J j.1 ⟨x,h⟩).1∈(ang j).source):=(ej.2.2.2.2.1 x).mp xj
    have same:i.1=j.1:=by
      by_contra h
      exact Set.disjoint_left.mp (disjoint h) di.choose dj.choose
    rcases i with ⟨l,i⟩
    rcases j with ⟨m,j⟩
    change l=m at same
    subst m
    letI : ChartedSpace Ω (Y l):=ch l
    exact c30rTod2_two_literal_crossing_charts_of_one_actual_signed_product_have_their_full_smooth_transition_through_the_original_face
      (B l) (J l) ax (2*T.a l) (K ⟨l,i⟩).chart (K ⟨l,j⟩).chart (ang ⟨l,i⟩) (ang ⟨l,j⟩)
      ei.2.2.2.2.1 ej.2.2.2.2.1 ei.2.2.2.2.2.2.2.1 ej.2.2.2.2.2.2.2.1 ei.2.2.2.1 ej.2.2.1 x xi xj
  exact ⟨⟨π,nonPos,linked,B,Bo,cover,disjoint,J,radial,roomMark,ang,K,paid,seam,overlap⟩⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_all_the_actual_finite_angular_rooms_build_their_real_signed_crossings_on_one_original_attachment

