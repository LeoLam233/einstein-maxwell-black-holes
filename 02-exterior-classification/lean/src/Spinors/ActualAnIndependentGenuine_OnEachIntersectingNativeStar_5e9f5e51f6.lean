import integration_tod3.SpinActualASeparateFramingOnTheGeometricSphereCollarKillsItsBoundaryCycleWithoutOneGlobalNerveStar
import integration_tod3.SpinActualFullSignedOverlapLift

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

def actualSpinWrittenIntersectionWithTheIndependentCollar (A:ActualSpatialMetricAtlas M) (V:TopologicalSpace.Opens M) (p:M) :
    TopologicalSpace.Opens SpaceModel:=
  ⟨(A.chart p).target∩(A.chart p).symm ⁻¹' (V:Set M),
    (A.chart p).symm.continuousOn.isOpen_inter_preimage (A.chart p).open_target V.isOpen⟩

theorem actual_spin_the_native_quaternion_references_are_produced_by_one_actual_oriented_smooth_spatial_frame_on_the_separate_collar
    (P:ActualC30RMarkedSpinPrelift A) (V:TopologicalSpace.Opens M) (W:M→SpaceModel→SpinRealMatrix)
    (sc:∀p,(actualSpinWrittenIntersectionWithTheIndependentCollar A V p:Set SpaceModel).Nonempty→
      SimplyConnectedSpace (actualSpinWrittenIntersectionWithTheIndependentCollar A V p))
    (ws:∀p i j,ContDiffOn ℝ ∞ (fun y=>W p y i j) (actualSpinWrittenIntersectionWithTheIndependentCollar A V p))
    (metric:∀p y,y∈(actualSpinWrittenIntersectionWithTheIndependentCollar A V p:Set SpaceModel)→
      (W p y).transpose*A.metric p y*W p y=1)
    (oriented:∀p y,y∈(actualSpinWrittenIntersectionWithTheIndependentCollar A V p:Set SpaceModel)→
      0<(P.coframe p y*W p y).det)
    (changeFrame:∀p q x,x∈(V:Set M)→x∈(A.chart p).source→x∈(A.chart q).source→
      W q (A.chart q x)=actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x))*W p (A.chart p x)) :
    ∃C:ActualSpinLocalReadOfIndependentCollarFrame P,C.window=V ∧
      ∀p x,x∈(V:Set M)→x∈(A.chart p).source→nativeSpinQMatrix (C.reference p x)=P.coframe p (A.chart p x)*W p (A.chart p x) := by
  classical
  let U:=actualSpinWrittenIntersectionWithTheIndependentCollar A V
  let R:=fun p y=>P.coframe p y*W p y
  have so (p:M) (y:SpaceModel) (hy:y∈(U p:Set SpaceModel)) :
      (R p y).transpose*R p y=1 ∧ (R p y).det=1:=by
    have e:(R p y).transpose*R p y=1:=by
      dsimp only [R];rw [Matrix.transpose_mul]
      calc
        _=(W p y).transpose*((P.coframe p y).transpose*P.coframe p y)*(W p y):=by noncomm_ring
        _=1:=by rw [P.coframeMetric p y hy.1,metric p y hy]
    have det:=congrArg Matrix.det e
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at det
    exact ⟨e,by nlinarith only [det,oriented p y hy,show 0<(R p y).det from oriented p y hy]⟩
  have lift (p:M):∃L:SpaceModel→NativeSpinQuaternion,
      (∀y∈(U p:Set SpaceModel),ContinuousAt L y) ∧
      ∀y∈(U p:Set SpaceModel),nativeSpinQNorm (L y)=1 ∧ nativeSpinQMatrix (L y)=R p y:=by
    by_cases ne:(U p:Set SpaceModel).Nonempty
    · let _ : SimplyConnectedSpace (U p):=sc p ne
      obtain ⟨y,hy⟩:=ne
      have smooth (i j:Ix3):ContDiffOn ℝ ∞ (fun y=>R p y i j) (U p):=
        actual_native_spin_matrix_product_smooth _ _ _ (fun a b=>(P.coframeSmooth p a b).mono (fun _ hw=>hw.1)) (ws p) i j
      obtain ⟨L,ls,lv,lq⟩:=actual_spin_SO3_smooth_lift_extends_in_its_real_domain (U p) ⟨y,hy⟩ (R p) smooth (so p)
      refine ⟨L,?_,lq⟩
      intro z hz
      have n:=(U p).isOpen.mem_nhds hz
      exact (((ls z hz).contDiffAt n).continuousAt).prodMk (continuousAt_pi.mpr fun j=>((lv j z hz).contDiffAt n).continuousAt)
    · exact ⟨fun _=>0,fun z hz=>False.elim (ne ⟨z,hz⟩),fun z hz=>False.elim (ne ⟨z,hz⟩)⟩
  choose L ls lq using lift
  let Q:=fun p x=>L p (A.chart p x)
  have mem (p x:M) (hv:x∈(V:Set M)) (hx:x∈(A.chart p).source):A.chart p x∈(U p:Set SpaceModel):=by
    refine ⟨(A.chart p).map_source hx,?_⟩
    change (A.chart p).symm (A.chart p x)∈(V:Set M);rwa [(A.chart p).left_inv hx]
  have qr (p x:M) (hv:x∈(V:Set M)) (hx:x∈(A.chart p).source):nativeSpinQMatrix (Q p x)=P.coframe p (A.chart p x)*W p (A.chart p x):=(lq p _ (mem p x hv hx)).2
  let C:ActualSpinLocalReadOfIndependentCollarFrame P:={
    window:=V
    op:=V.isOpen
    reference:=Q
    continuous:=fun p x hv hx=>(ls p _ (mem p x hv hx)).comp ((A.chart p).continuousAt hx)
    unit:=fun p x hv hx=>(lq p _ (mem p x hv hx)).1
    reads:=by
      intro p q x hv hp hq
      rw [qr p x hv hp,qr q x hv hq,changeFrame p q x hv hp hq,←Matrix.mul_assoc,←P.physical p q x hp hq,Matrix.mul_assoc] }
  exact ⟨C,rfl,qr⟩

#print axioms actual_spin_the_native_quaternion_references_are_produced_by_one_actual_oriented_smooth_spatial_frame_on_the_separate_collar
end
end EMClassification.Tod3.SpinObstruction