import C30RSeatSpin.OriginalPhysicalTheTrueAttachedCrossingReceivesTheActualGaussRoomThroughItsSameExactRegularInverseR2

namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix TopologicalSpace
open Tod4 SpinEnd SpinClifford Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin Tod3.SpinEnd.C30RSeatSpin EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "R₀" => (ℝ×Ω)
local notation "Rr" => actualFaceReflectLinear
variable {M S Z X Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace X][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

theorem c30rTod2_the_actual_attached_finite_Gauss_room_retains_its_original_positive_events_and_its_one_literal_registered_inverse
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:D.a=1)(ea:D.electric=Qe.a)(eb:D.magnetic=Qe.b)(et:D.twist=Qe.ψ)
    (w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (U:Set X)(Uo:IsOpen U)[Nonempty U](π:U≃ₜQ)
    (W:ActualTopologicalProductCollar Q Y)(reg:OpenPartialHomeomorph Q (ℝ×Y))
    (regSrc:(W.U:Set Q)⊆reg.source)
    (regVal:∀q:W.U,(W.coordinates q).1=(reg q.val).2 ∧ Real.exp (-(W.coordinates q).2.val)=(reg q.val).1)
    (project:X→Z)(old:Q→Z)(inj:Injective old)(linked:∀q:Q,project (π.symm q).val=old q)
    (θ k:OpenPartialHomeomorph Y Ω)(narrow:(θ.symm:Ω→Y)=k.symm)
    (e:OpenPartialHomeomorph X V)(ρ:X≃ₜX)
    (keep:∀x∈e.source,ρ x∈e.source)
    (coord:∀x∈e.source,e (ρ x)=actualGraphFaceReflect (e x))
    (a:ℝ)(small:a≤Real.exp (-W.lower))
    (tar:e.target=originalCylinderAxisCL ⁻¹' (Ioo (-a) a×ˢ(θ.target:Set Ω)))
    (side:∀x∈e.source,x∈U↔0<(originalCylinderAxisCL (e x)).1)
    (h:V→ℝ)(F:E→M)(O:Set E)(O₀:Set V)(B:E→ChartBilinear)(A:Cov2)(T:E→E):
    let L:=Real.exp (-W.lower)
    let ax:=originalCylinderAxisCL
    let Yp:=c30rTod6ActualRegularAngularPoint
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>D.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let kpos:=actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π e
    let J:=actualStationaryGraphWrittenInclusion h
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ∀attach:Y×Ico (0:ℝ) L→Z,
    (∀q:W.U,old q.val=attach ((W.coordinates q).1,
      ⟨Real.exp (-(W.coordinates q).2.val),⟨(Real.exp_pos _).le,
        Real.exp_lt_exp.mpr (neg_lt_neg (W.coordinates q).2.property)⟩⟩)) →
    (∀x∈e.source,∀p:0<(ax (e x)).1,∀l:(ax (e x)).1<L,
      project x=attach (θ.symm (ax (e x)).2,⟨(ax (e x)).1,p.le,l⟩)) →
    (∀q,H.actualOrbitProjection (σ q)=q) →
    ContMDiff CutModel STModel ∞ σ →
    ContMDiff CutModel STModel ∞ κ →
    ContDiffOn ℝ ∞ h O₀ →
    ContDiffOn ℝ ∞ B O → ContDiffOn ℝ ∞ T O →
    (∀i j,ContDiffOn ℝ ∞ (fun z=>A z i j) O) →
    (∀z∈O,T (Rr z)=Rr (T z)) →
    (∀z∈O,∀u v,B (Rr z) (Rr u) (Rr v)=B z u v) →
    actualGraphFaceMetricPull A=A →
    (∀z∈O,B z (eAxis 0) (eAxis 0)<0 ∧ chartB A z (eAxis 0) (eAxis 0)<0 ∧ (1/2:ℝ)<1+B z (T z) (T z)) →
    MapsTo J O₀ O →
    (∀z∈O,(A z).transpose=A z ∧ IsUnit (A z).det ∧
      ∃L:E≃L[ℝ]E,∀u v,chartB A z u v=graphMinkowskiPair (L u) (L v)) →
    (∀y∈O₀,0<actualGraphNativeFullJetPressure A (actualGraphFullJetDisplay h y)) →
    (∀y:V,h (actualGraphFaceReflect y)= -h y) →
    (∀p∈Ioo (-a) a×ˢ(θ.target:Set Ω),Yp p∈O₀ ∧
      (0<p.1→let q:=reg.symm (p.1,k.symm p.2)
        let z:=J (Yp p)
        F z=κ q ∧ ContMDiffAt STModel STModel ∞ F z ∧ mfderiv STModel STModel F z (T z)=H.T (F z) ∧
        ∀u v,B z u v=H.g (F z) (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v) ∧
          chartB A z u v=c30rGlobalSharpTensor Qe 0 (F z)
            (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v))) →
    ∃K:ActualSpinMetricDoubleRoom X,
      K.chart=e ∧ ContMDiffOn CutModel NativeSpaceModel ∞ kpos kpos.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ kpos.symm kpos.target ∧
      (∀y∈kpos.target,K.gram y=restMassActualNativeSpatialSectionPull (κ∘kpos.symm) met y) ∧
      (∀y∈K.chart.target,∀i j,K.gram y i j=K.gram y j i) ∧
      (∀y∈K.chart.target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (K.gram y) v) ∧
      (∀x∈K.chart.source,K.compatibleAt (K.copy ρ) x ∧
        (actualSpatialTransferMatrix (fderiv ℝ (K.chart∘ρ∘K.chart.symm) (K.chart x))).det= -1) ∧
      (∀y∈e.target,y∈O₀) ∧
      (∀y∈kpos.target,kpos.symm y=reg.symm ((ax y).1,k.symm (ax y).2)) ∧
      (∀y∈kpos.target,κ (kpos.symm y)=F (J y) ∧ ContMDiffAt STModel STModel ∞ F (J y) ∧
        mfderiv STModel STModel F (J y) (T (J y))=H.T (F (J y)) ∧ ∀u v,
        B (J y) u v=H.g (F (J y)) (mfderiv STModel STModel F (J y) u) (mfderiv STModel STModel F (J y) v) ∧
        chartB A (J y) u v=c30rGlobalSharpTensor Qe 0 (F (J y))
          (mfderiv STModel STModel F (J y) u) (mfderiv STModel STModel F (J y) v)):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro L ax Yp σ κ kpos J met attach oldIn attachRead sec σs κs hs Bs Ts As Tturn Bturn Aturn time into lor press odd read
  have yExact(y:V):Yp (ax y)=y:=by
    have eq:ax.symm (ax y)=Yp (ax y):=c30rTod2_the_unscaled_regular_product_slots_and_reflection_are_exactly_the_real_original_signed_spatial_coordinates.1 (ax y)
    exact eq.symm.trans (ax.symm_apply_apply y)
  have sub:e.target⊆O₀:=by
    intro y hy
    have ky:ax y∈Ioo (-a) a×ˢ(θ.target:Set Ω):=by
      rw [tar] at hy
      exact hy
    exact yExact y ▸ (read (ax y) ky).1
  have plus(q:V)(hq:q∈kpos.target):
      kpos.symm q=reg.symm ((ax q).1,k.symm (ax q).2):=by
    let I:=ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
    let x:=e.symm q
    have xE:x∈e.source:=e.map_target hq.1
    have xI:x∈I.target:=hq.2.1
    have xU:x∈U:=(ActualSpatialMetricAtlas.restrictOpenInclusion_target U Uo) ▸ xI
    let xx:U:=⟨x,xU⟩
    have Ixx:I xx=x:=ActualSpatialMetricAtlas.restrictOpenInclusion_apply U Uo xx
    have Isrc:I.source=univ:=Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
    have inv:I.symm x=xx:=Ixx ▸ I.left_inv (Isrc.symm ▸ mem_univ xx)
    have qread:e x=q:=e.right_inv hq.1
    have pos:0<(ax (e x)).1:=(side x xE).mp xU
    have py:ax (e x)∈Ioo (-a) a×ˢ(θ.target:Set Ω):=by
      have hm:=e.map_source xE
      rw [tar] at hm
      exact hm
    have lo:(ax (e x)).1<L:=py.1.2.trans_le small
    have back:π xx=reg.symm ((ax (e x)).1,θ.symm (ax (e x)).2):=
      (c30rTod2_the_original_positive_attached_point_at_a_true_regular_coordinate_has_the_same_literal_native_spatial_inverse
        W reg regSrc regVal U π project old inj linked attach oldIn xx _ _ pos lo (attachRead x xE pos lo)).2.2.2
    change π (I.symm x)=_
    rw [inv,back,qread,narrow]
  have phys(y:V)(hy:y∈kpos.target):κ (kpos.symm y)=F (J y) ∧ ContMDiffAt STModel STModel ∞ F (J y) ∧
      mfderiv STModel STModel F (J y) (T (J y))=H.T (F (J y)) ∧ ∀a b,
      B (J y) a b=H.g (F (J y)) (mfderiv STModel STModel F (J y) a) (mfderiv STModel STModel F (J y) b) ∧
      chartB A (J y) a b=c30rGlobalSharpTensor Qe 0 (F (J y))
        (mfderiv STModel STModel F (J y) a) (mfderiv STModel STModel F (J y) b):=by
    let I:=ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
    have pos:0<(ax y).1:=by
      have ip:e.symm y∈I.target:=hy.2.1
      have up:e.symm y∈U:=(ActualSpatialMetricAtlas.restrictOpenInclusion_target U Uo) ▸ ip
      have hp:0<(ax (e (e.symm y))).1:=(side _ (e.map_target hy.1)).mp up
      rwa [e.right_inv hy.1] at hp
    have full:ax y∈Ioo (-a) a×ˢ(θ.target:Set Ω):=by
      have hm:y∈e.target:=hy.1
      rw [tar] at hm
      exact hm
    have data:=(read (ax y) full).2 pos
    rw [yExact y] at data
    rw [plus y hy]
    exact ⟨data.1.symm,data.2⟩
  obtain ⟨K,eq,pf,pb,G,sym,pos,flip⟩:=
    c30rTod2_the_same_actual_finite_shape_signed_pressure_and_original_positive_events_supply_its_true_native_even_Gauss_room
      D Qe unit ea eb et w gap U Uo π e ρ keep coord h F O B A T sec σs κs (hs.mono sub) Bs Ts As Tturn Bturn Aturn time
      (fun z hz=>into (sub hz)) (fun z hz=>lor (J z) (into (sub hz))) (fun z hz=>press z (sub hz)) (fun z _=>odd z) phys
  have kEq:actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π K.chart=kpos:=
    congrArg (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π) eq
  rw [kEq] at pf pb
  exact ⟨K,eq,pf,pb,G,sym,pos,flip,sub,plus,phys⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_actual_attached_finite_Gauss_room_retains_its_original_positive_events_and_its_one_literal_registered_inverse