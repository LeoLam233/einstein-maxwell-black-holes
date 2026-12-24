import C30RSeatSpin.OriginalPhysicalEachActualFiniteEndHasOneLiteralFiniteCoverOfItsOwnSignedInwardAngularRoomsR3
import C30RSeatSpin.OriginalPhysicalTheSameAttachedFiniteGaussRoomRetainsEveryPositiveEventAndItsLiteralRegisteredInverse
import C30RSeatSpin.OriginalPhysicalEachOnePrescribedConvexAngularMarkKeepsItsExactSignedCrossingOnTheSameAttachedProductR2
import C30RSeatSpin.OriginalPhysicalTheSameChosenOriginalAngleRestrictsToItsOwnConvexFootWithBothUnchangedSmoothReaders

/-! Each finite-room metric and positive spacetime writer inhabit one
fixed signed product of the actual attachment. Its old angular
variable is restricted rather than replaced. -/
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
variable {M S Z X Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

set_option maxRecDepth 11000 in
theorem c30rTod2_one_actual_finite_attached_angle_has_its_own_unchanged_signed_Gauss_metric_and_positive_original_writer
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(ea:N.electric=Qe.a)(eb:N.magnetic=Qe.b)(et:N.twist=Qe.ψ)
    (θ:ℝ)(w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (U:Set X)(Uo:IsOpen U)[Nonempty U](π:U≃ₜQ)
    (W:ActualTopologicalProductCollar Q Y)(reg:OpenPartialHomeomorph Q (ℝ×Y))
    (regSrc:(W.U:Set Q)⊆reg.source)
    (regVal:∀q:W.U,(W.coordinates q).1=(reg q.val).2 ∧ Real.exp (-(W.coordinates q).2.val)=(reg q.val).1)
    (project:X→Z)(old:Q→Z)(inj:Injective old)(linked:∀q:Q,project (π.symm q).val=old q)
    (B:Set X)(Bo:IsOpen B)(J₀:B≃ₜY×Ioo (-(1/2:ℝ)) (1/2))
    (r:X→ℝ)(ρ:X≃ₜX)(keep:∀x:B,ρ x.val∈B)
    (turn:∀x:B,(J₀ ⟨ρ x.val,keep x⟩).1=(J₀ x).1 ∧ (J₀ ⟨ρ x.val,keep x⟩).2.val= -(J₀ x).2.val)
    (read:∀x:B,(J₀ x).2.val=r x.val)
    (side:∀x,x∈U↔0<r x)
    (a:ℝ)(ap:0<a)(small:a≤Real.exp (-W.lower))
    (V₀:Set Z)(R₀:V₀≃ₜY×Ico (0:ℝ) (Real.exp (-W.lower)))
    (attach:Y×Ico (0:ℝ) (Real.exp (-W.lower))→Z)
    (atRead:∀q:V₀,attach (R₀ q)=q.val)
    (loc:∀x:B,∃h:project x.val∈V₀,(J₀ x).1=(R₀ ⟨project x.val,h⟩).1 ∧
      (R₀ ⟨project x.val,h⟩).2.val=2*a*|r x.val|)
    (oldIn:∀q:W.U,old q.val=attach ((W.coordinates q).1,
      ⟨Real.exp (-(W.coordinates q).2.val),⟨(Real.exp_pos _).le,
        Real.exp_lt_exp.mpr (neg_lt_neg (W.coordinates q).2.property)⟩⟩))
    (ch:ChartedSpace Ω Y)(c:ℝ)(y:Y)
    (R:C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient N Qe θ w ch reg c y)
    (deep:a≤R.radius):
    letI : ChartedSpace Ω Y := ch
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let j:=actualStationaryGraphWrittenInclusion R.roof
    (∀q,H.actualOrbitProjection (σ q)=q) →
    ContMDiff CutModel STModel ∞ σ → ContMDiff CutModel STModel ∞ κ →
    ∃ (ang:OpenPartialHomeomorph Y Ω) (K:ActualSpinMetricDoubleRoom X),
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
            (mfderiv STModel STModel R.writer (j z) u) (mfderiv STModel STModel R.writer (j z) v)):=by
  letI:ChartedSpace Ω Y:=ch
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ κ met j sec ss ks
  obtain ⟨ang,src,tar,conv,_,narrow,fw,bw⟩:=
    c30rTod2_the_chosen_original_angular_reader_restricts_to_its_actual_small_convex_foot_without_changing_either_smooth_direction
      R.k R.angle R.target R.convex R.forward R.backward
  obtain ⟨f,fs,ft,fc,fr,fturn,sign,attachments⟩:=
    c30rTod2_one_prescribed_convex_mark_on_the_same_actual_attached_signed_product_keeps_its_real_crossing_and_exact_original_positive_incidence
      B Bo a (Real.exp (-W.lower)) ap J₀ project r ρ keep turn read V₀ R₀ attach atRead loc y ang conv
  obtain ⟨Eo,ref,Gs,Ts,As,Tturn,Gturn,Aturn,time,lor,mix,Wo,base,hs,into,odd,press,es,bs,ps,Br,
    safe,ωs,βs,ssr,al,positive,rows,flight⟩:=R.actual
  have tiny(p:ℝ×Ω)(hp:p∈Ioo (-a) a×ˢang.target):p∈Ioo (-R.radius) R.radius×ˢ(R.angle:Set Ω):=
    ⟨⟨(neg_le_neg deep).trans_lt hp.1.1,hp.1.2.trans_le deep⟩,tar ▸ hp.2⟩
  have sf(x:X)(hx:x∈f.source):x∈U↔0<(ax (f x)).1:=(side x).trans (sign x hx)
  obtain ⟨K,keq,kf,kb,g,sy,pd,par,sub,plus,phys⟩:=
    c30rTod2_the_actual_attached_finite_Gauss_room_retains_its_original_positive_events_and_its_one_literal_registered_inverse
      N Qe unit ea eb et w gap U Uo π W reg regSrc regVal project old inj linked ang R.k narrow
      f ρ (fun x hx=>(fturn x hx).1) (fun x hx=>(fturn x hx).2) a small ft sf
      R.roof R.writer R.ambient R.spatial R.rawGram R.parameterZero R.time
      attach oldIn attachments sec ss ks hs Gs Ts As Tturn (fun z _=>Gturn z) Aturn time into lor press odd
      (fun p hp=>let read:=flight p (tiny p hp);⟨read.1,fun h=>let result:=read.2 h;⟨result.1,result.2.2⟩⟩)
  have posW(z:V)(hz:z∈(actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π f).target):
      j z∈R.positiveWedge:=by
    let L:=ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
    have xp:f.symm z∈L.target:=hz.2.1
    have xu:f.symm z∈U:=(ActualSpatialMetricAtlas.restrictOpenInclusion_target U Uo) ▸ xp
    have p0:0<(ax z).1:=by
      have x:= (sf (f.symm z) (f.map_target hz.1)).mp xu
      rwa [f.right_inv hz.1] at x
    have za:ax z∈Ioo (-a) a×ˢang.target:=by
      have h:z∈f.target:=hz.1
      rw [ft] at h
      exact h
    have jz:=((flight (ax z) (tiny _ za)).2 p0).2.1
    have align:c30rTod6ActualRegularAngularPoint (ax z)=z:=
      (c30rTod2_the_unscaled_regular_product_slots_and_reflection_are_exactly_the_real_original_signed_spatial_coordinates.1 (ax z)).symm.trans
        (originalCylinderAxisCL.symm_apply_apply z)
    rw [align] at jz
    exact jz
  refine ⟨ang,K,src,tar,fw,bw,?_,?_,?_,?_,?_,?_,fun x hx=>(par x hx).1,sy,pd,?_,?_,?_,?_,?_⟩
  · rw [keq];exact fs
  · rw [keq];exact ft
  · rw [keq];exact fc
  · rw [keq];exact fr
  · rw [keq];exact fturn
  · rw [keq]
    exact sf
  · rw [keq];exact kf
  · rw [keq];exact kb
  · rw [keq];exact g
  · rw [keq];exact sub
  · rw [keq]
    intro z hz
    have p:=phys z hz
    exact ⟨p.1,posW z hz,p.2⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_one_actual_finite_attached_angle_has_its_own_unchanged_signed_Gauss_metric_and_positive_original_writer
