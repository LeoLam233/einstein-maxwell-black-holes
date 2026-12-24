import C30RSeatHorizontalFullConormal
import C30RSeatHorizontalRegisteredRank
import C30RSeatHorizontalLiftedNormal
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

def c30rLocalTransformedFiber (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (y:M)
    (l:TVec y→L[ℝ]ℝ) (u v:TVec y):ℝ :=
  let D:=actualPhysicalD H Q.a Q.b Q.ψ s y
  let P:=actualRankLift y (H.T y) l D
  D*H.g y (P u) (P v)

def C30RNativeRegisteredGauge (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (y:M) (l:TVec y→L[ℝ]ℝ) : Prop :=
  ∃ (p:H.outside) (W:ActualAffinePhysicalBox H p) (x:SpaceTimeModel) (w:SpaceTimeModel→V4),
    x∈W.dom ∧ W.c30rPositive Q ∧ W.c30rPrimitive Q s w ∧
    (∀ v∈W.dom,actualPhysicalChi H Q.a Q.b Q.ψ s (W.read v).val≠0→
      (∃ K:R4,IsUnit K.det ∧ W.c30rMetric Q w (Real.arccos s) v=K.transpose*ηLorentzFour*K) ∧
      ActualRotationAt W.metric (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell
        (W.originalCorrected Q.a Q.b) (fun _=>w) (Real.arccos s) v) ∧ ∃ (_read:c30rOriginalBoxRead W x=y) (J:SpaceTimeModel≃L[ℝ]TVec y),
      HEq J.toContinuousLinearMap (mfderiv STModel STModel (c30rOriginalBoxRead W) x) ∧
      J (eAxis 0)=H.T y ∧ (∀ u,l (J u)=c30rGaugeOne (w x) u) ∧
      (∀ u v,chartB (W.c30rMetric Q w (Real.arccos s)) x u v=c30rLocalTransformedFiber Q s y l (J u) (J v))

/-- The registered rotation's genuine local metric, at any original
event, is exactly the original-fiber rank expression on all vectors
(not just a form with the same signature). The true angle primitive,
coordinate read and invertible derivative are outputs. -/
theorem c30rOriginalEventHasRegisteredFiber
    (Q:ActualNormalizedErnstPotentials H) (q:H.outside) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) :
    ∃ l:TVec q.val→L[ℝ]ℝ,C30RNativeRegisteredGauge Q s q.val l ∧ l (H.T q.val)=1-actualPhysicalD H Q.a Q.b Q.ψ s q.val := by
  obtain ⟨W,orient,room,fam⟩:=Q.local_physical_action q
  let x:=actualAxisRepack.symm (0,W.q)
  have hx:x∈W.dom:=(actual_affineTimeCell_geometry _ _ W.radius_pos).2.2.1
  have ret:c30rOriginalBoxRead W x=q.val:=congrArg Subtype.val W.center
  obtain ⟨w,good⟩:=W.c30rPrimitive_exists Q fam.some s
  have wn (v:SpaceTimeModel) (hv:v∈W.dom):w v 0=1-(registeredAngleDenPoly (W.c30rU Q)).eval v s:=by
    rw [actual_registered_den_poly_eval,W.c30rPhysicalChi_read Q s v hv];exact good.2.1 v hv
  obtain ⟨_,_,_,_,_,physical⟩:=actual_classification_c30r_local_action W.dom W.metric
    (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b)
    room (W.originalPhi_stationary Q.a Q.b Q.aFlow Q.bFlow) W.originalMaxwell_stationary s hs.1 hs.2 w good.1 wn good.2.2
  let r:=c30rOriginalBoxRead W
  let y:=r x
  obtain ⟨J,jd,jt⟩:=c30rActualStationaryBoxTangentEquiv W x hx
  obtain ⟨l,pull,lt⟩:=c30rActualLocalPrimitiveIsReadInOriginalFiber W Q s w good x hx
  have old:∀ u v:SpaceTimeModel,chartB W.metric x u v=H.g y (J u) (J v):=by
    have sm:ContMDiffAt STModel STModel ∞ r x:=
      ((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn W.smooth).contMDiffAt (W.dom_open.mem_nhds hx)
    have eq:=rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient r H.g x q.val sm (W.physical x hx)
    have row (i j:Ix4):W.metric x i j=H.g y (mfderiv STModel STModel r x (eAxis i)) (mfderiv STModel STModel r x (eAxis j)) :=
      congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) eq.symm
    intro u v
    have vj (k:SpaceTimeModel):J k=mfderiv STModel STModel r x k:=DFunLike.congr_fun jd k
    exact (c30rNativeTensorFromActualChartRows H.g W.metric r x row u v).trans (by rw [vj u,vj v])
  let D:=actualPhysicalD H Q.a Q.b Q.ψ s y
  let A:=c30rCoordinateRankLift (w x) D
  let P:=actualRankLift y (H.T y) l D
  have actual (u:SpaceTimeModel):l (J u)=c30rGaugeOne (w x) u:=by
    exact (congrArg l (DFunLike.congr_fun jd u)).trans (pull u)
  have pullRank (u:SpaceTimeModel):J (A u)=P (J u):=by
    change J (u+(D⁻¹*c30rGaugeOne (w x) u) • eAxis 0)=J u+(l (J u)/D) • H.T y
    rw [map_add,map_smul,jt,actual]
    rw [div_eq_mul_inv,mul_comm]
  have reg:C30RNativeRegisteredGauge Q s y l:=by
    refine ⟨q,W,x,w,hx,orient,good,(fun v hv chi=>physical v hv (fun e=>chi ((W.c30rPhysicalChi_read Q s v hv).symm.trans e))),rfl,J,heq_of_eq jd,jt,actual,?_⟩
    intro u v
    change chartB (W.c30rMetric Q w (Real.arccos s)) x u v=D*H.g y (P (J u)) (P (J v))
    calc
      _=D*chartB W.metric x (A u) (A v):=c30rRegisteredMetricOnTrueCoordinateLift W Q w x hx s hs u v
      _=D*H.g y (J (A u)) (J (A v)):=congrArg (fun k:ℝ=>D*k) (old _ _)
      _=_:=by rw [pullRank,pullRank]
  have exist:∃ l:TVec y→L[ℝ]ℝ,C30RNativeRegisteredGauge Q s y l ∧ l (H.T y)=1-actualPhysicalD H Q.a Q.b Q.ψ s y:=⟨l,reg,lt⟩
  exact ret ▸ exist

#print axioms c30rOriginalEventHasRegisteredFiber
end
end EMClassification.Tod4
