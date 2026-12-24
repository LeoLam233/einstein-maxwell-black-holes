import C30RTod5EachTrueSignedOuterCoordinateReadsTheLiteralOldHarmonicOrbitAtItsOwnUnroundedPhysicalRadiusOnItsWholeOpenGermR2
import C30RTod5TheRawOriginalMetricOfEveryActualSignedRoomIsTheLiteralStationaryPullbackByItsOwnTrueOriginalOrbitReaderR2
import C30RTod5TheTrueMarkedOuterAnnulusHasItsOriginalClockTimelikeThroughoutTheActualFlatCutoffR3
import C30RSeatEndsTheSameTrueCorotatingDilatedEventReadsBothOriginalPhysicalFourTensorsByExactlyTheComposedNativeJacobianInsideEveryRealPositiveReceivingRoomR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y I₁:I→Type*}[∀i,TopologicalSpace (Y i)]

set_option maxHeartbeats 0 in
/-- On both actual filled pages the raw part of the real AF switch
is precisely the Cartesian original metric pulled through the
stationary lift of its own signed physical polar coordinates.
The original clock is left alone. -/
theorem c30rTod5_the_genuine_outer_switch_raw_tensor_uses_exactly_its_own_harmonic_cartesian_point_and_its_true_signed_polar_jacobian_with_the_full_original_cartesian_rechart
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)(Bpos:0<B)
    (reader:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)
    (p:I→OpenPartialHomeomorph ℝ ℝ)(θ:∀i,I₁ i→OpenPartialHomeomorph (Y i) Ω)
    {φ:I→ℝ→ℝ}(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σi,I₁ i) Ω)
    (j:Σi,I₁ i)(mark:Y j.1→ActualEndUnitSphere)(n:Ω→SpaceModel)
    (src:(e j.1).source=eAF.source)
    (angs:∀q,((e j.1) q).1=(eAF q).1 ∧ mark ((e j.1) q).2=(eAF q).2)
    (marked:∀β∈(θ j.1 j.2).target,n β=(mark ((θ j.1 j.2).symm β)).val)
    (g:ℝ)(gp:0<g)(shape:∀x,p j.1 x=g*(Real.exp (c j.1)-Real.exp x))
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j x,x∈(A.terminal j).source→((A.terminal j x).1.val,(A.terminal j x).2)=c30rTod5PhysicalRimChart e p θ j x.val)
    (native:letI:=H.actualOrbitChartedSpace; ∀q y,y∈(A.core q).source→
      y.val∈(extChartAt CutModel q).source ∧ L (A.core q y)=(extChartAt CutModel q) y.val)
    (u:Bool×Q)(x:ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q))):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let y:=C.chart (.inr j) x
    let z:=actualAxisRepack.symm (0,y)
    let rad:=c30rTod5NativeSignedAffineRadius true (c30rTod5OriginalRatioScale true (c j.1)) g
    let P:=fun w:SpaceModel=>rad (L.symm w).1 • n (L.symm w).2
    let D:=c30rTod5StationaryLiftOfOriginalSpatialChange P
    let Y:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
    let G₀:=restMassActualNativeSpacetimeTensorPull Y H.g (restTimeWrittenSlice 0 (P y))
    x∈(C.chart (.inr j)).source→x∈(C.chart (.inl u)).source→DifferentiableAt ℝ P y→
    let J:=fun i l:Ix3=>(fderiv ℝ P y (endUnitAxis l)) i
    let J₄:=actualFillingStationaryBlock J
    P y∈k.target ∧ ‖P y‖=rad (L.symm y).1 ∧
      (∀w∈(C.chart (.inr j)).target,
        k ((C.chart (.inr j)).symm w).val.2.val=P w ∧
        ((C.chart (.inr j)).symm w).val.2.val∈k.source) ∧
      c30rTod5RawFromOneActualOriginalHome N Qe C (.inr j) u.1 u.2 1 y=J₄.transpose*G₀*J₄:=by
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  intro C y z rad P D Y G₀ xs xo dp J J₄
  obtain ⟨r,rb,rp,rc,kt,eSrc,ks,ki,cut⟩:=AF
  let i:C30RTod5SignedFillIndex H (Σ i:I,I₁ i):=.inr j
  let V:=c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C i
  have exactRead (w:SpaceModel)(S:w∈(C.chart i).target):
      let q:=c30rTod5TrueOriginalOrbitReaderOfSignedRoom C i w
      k q=P w ∧ q∈k.source ∧ ‖P w‖=rad (L.symm w).1:=by
    intro q
    obtain ⟨rp,ps,θT,qs,qe,inv,_⟩:=
      c30rTod5_each_outer_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius
        e c p θ X L A dom read j g gp shape w S
    have es:q∈eAF.source:=src ▸ qs
    have info:q∈k.source ∧ B<‖k q‖:=by
      have hz:q∈{q | q∈k.source ∧ B<‖k q‖}:=by rw [←eSrc];exact es
      exact hz
    have nn:0<‖k q‖:=Bpos.trans info.2
    obtain ⟨dread,aread⟩:=reader q es
    obtain ⟨first,second⟩:=angs q
    change (e j.1) q=(Real.log (rad (L.symm w).1),(θ j.1 j.2).symm (L.symm w).2) at qe
    rw [qe] at first second
    dsimp only at first second
    have rp₀:0<rad (L.symm w).1:=rp
    have radialLog:Real.log ‖k q‖=Real.log (rad (L.symm w).1):=
      dread.symm.trans first.symm
    have eq:‖k q‖=rad (L.symm w).1:=by
      calc
        _=Real.exp (Real.log ‖k q‖):=(Real.exp_log nn).symm
        _=Real.exp (Real.log (rad (L.symm w).1)):=congrArg Real.exp radialLog
        _=_:=Real.exp_log rp₀
    have sy:n (L.symm w).2=‖k q‖⁻¹ • k q:=by
      rw [marked _ θT,second,aread]
    have E₀:P w=k q:=by
      change rad (L.symm w).1 • n (L.symm w).2=_
      rw [←eq,sy,smul_smul,mul_inv_cancel₀ nn.ne',one_smul]
    exact ⟨E₀.symm,info.1,E₀ ▸ eq⟩
  have yw:y∈(C.chart i).target:=(C.chart i).map_source xs
  have Nw:=exactRead y yw
  have pt:P y∈k.target:=Nw.1 ▸ k.map_source Nw.2.1
  have back:∀ᶠ w:E in 𝓝 z,(actualAxisRepack w).2∈(C.chart i).target:=
    (continuous_snd.comp actualAxisRepack.continuous).continuousAt
      ((C.chart i).open_target.mem_nhds (by
        change (actualAxisRepack z).2∈(C.chart i).target
        rw [show actualAxisRepack z=(0,y) from ContinuousLinearEquiv.apply_symm_apply _ _]
        exact yw))
  have eq:V=ᶠ[𝓝 z] (Y∘D):=by
    filter_upwards [back] with w W
    obtain ⟨v,vS,_⟩:=exactRead (actualAxisRepack w).2 W
    change (N.product ((actualAxisRepack w).1,c30rTod5TrueOriginalOrbitReaderOfSignedRoom C i (actualAxisRepack w).2)).val=_
    have ytime:(D w) 0=(actualAxisRepack w).1:=by
      change (actualAxisRepack (D w)).1=_
      change (actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack w).1,P (actualAxisRepack w).2))).1=_
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have yr:restActualGraphProjection (D w)=P (actualAxisRepack w).2:=by
      change (actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack w).1,P (actualAxisRepack w).2))).2=_
      rw [ContinuousLinearEquiv.apply_symm_apply]
    change _=(N.product ((1:ℝ)*(D w) 0,k.symm (restActualGraphProjection (D w)))).val
    rw [one_mul,ytime,yr,←v,k.left_inv vS]
  have dY:ContMDiffOn STModel STModel ∞ Y (restActualGraphProjection ⁻¹' k.target):=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      (rest_mass_actual_product_chart_read_smooth N.product k 1 N.productSmooth ki)
  have E₀:D z=restTimeWrittenSlice 0 (P y):=by
    change actualAxisRepack.symm ((actualAxisRepack z).1,P (actualAxisRepack z).2)=_
    rw [show actualAxisRepack z=(0,y) from ContinuousLinearEquiv.apply_symm_apply _ _]
    apply (actualAxisRepack.injective)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · change (0:ℝ)=(restTimeWrittenSlice 0 (P y)) 0
      simp [restTimeWrittenSlice,restSpatialToSpaceTime,restSpatialToSpaceTimeLinear,eAxis]
    · exact (rest_actual_graph_projection_slice 0 (P y)).symm
  have Yd:MDifferentiableAt STModel STModel Y (D z):=
    (dY.contMDiffAt ((k.open_target.preimage restActualGraphProjection.continuous).mem_nhds
      (by rw [show D z=restTimeWrittenSlice 0 (P y) from E₀];simpa only [mem_preimage,rest_actual_graph_projection_slice] using pt))).mdifferentiableAt (by simp)
  have vel:=c30rTod5_the_original_stationary_spatial_change_has_its_exact_time_block_jacobian P z
    (show DifferentiableAt ℝ P (actualAxisRepack z).2 by simpa only [z,ContinuousLinearEquiv.apply_symm_apply] using dp)
  have raw:=c30rTod5_the_true_raw_positive_side_of_each_signed_room_is_the_original_metric_of_its_actual_stationary_event_writer
    N Qe A L native i u.1 u.2 x xs xo
  have body:=EMClassification.C30RSeatEnds.the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    Y V H.g D z vel.1 Yd eq
  refine ⟨pt,Nw.2.2,fun w W=>⟨(exactRead w W).1,(exactRead w W).2.1⟩,?_⟩
  rw [raw.2,body]
  change (actualChartJacobian D z).transpose*restMassActualNativeSpacetimeTensorPull Y H.g (D z)*actualChartJacobian D z=_
  rw [vel.2,E₀,show (actualAxisRepack z).2=y from congrArg Prod.snd (ContinuousLinearEquiv.apply_symm_apply actualAxisRepack (0,y))]
  have Jsame:actualSpatialJacobian P y=J:=by
    ext a b
    exact actual_spatial_transfer_axis (fderiv ℝ P y) a b
  rw [Jsame]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_outer_switch_raw_tensor_uses_exactly_its_own_harmonic_cartesian_point_and_its_true_signed_polar_jacobian_with_the_full_original_cartesian_rechart
