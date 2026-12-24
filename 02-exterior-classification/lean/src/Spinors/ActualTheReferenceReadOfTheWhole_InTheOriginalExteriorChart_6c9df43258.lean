import integration_tod3.SpinActualTheSeparatePhysicalAnnularCoordinateCarriesTheSameMetricAndOrientationInEveryNativeStar
import integration_tod3.SpinActualAnInvertiblePhysicalAnnularCoframeHasANaturalSmoothSOThreeNormalization

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_the_global_physical_annular_chart_yields_smooth_native_quaternion_reads_and_their_exact_intrinsic_frame_matrices
    (P:ActualC30RMarkedSpinPrelift A) (e:OpenPartialHomeomorph M SpaceModel)
    (sc:∀p,(actualSpinAnnularChartOverlap e (A.chart p):Set SpaceModel).Nonempty→SimplyConnectedSpace (actualSpinAnnularChartOverlap e (A.chart p)))
    (fwd:∀p,ContDiffOn ℝ ∞ (actualSpinAnnularForward e (A.chart p)) (actualSpinAnnularChartOverlap e (A.chart p)))
    (back:∀p,ContDiffOn ℝ ∞ (actualSpinAnnularForward (A.chart p) e) (actualSpinAnnularChartOverlap (A.chart p) e)) :
    ∃(C:ActualSpinLocalReadOfIndependentCollarFrame P) (L:M→SpaceModel→NativeSpinQuaternion),C.window=e.source ∧
      (∀p x,C.reference p x=L p (e x)) ∧
      (∀p,ContDiffOn ℝ ∞ (fun y=>(L p y).1) (actualSpinAnnularChartOverlap e (A.chart p))) ∧
      (∀p j,ContDiffOn ℝ ∞ (fun y=>(L p y).2 j) (actualSpinAnnularChartOverlap e (A.chart p))) ∧
      ∀p x,x∈e.source→x∈(A.chart p).source→nativeSpinQMatrix (C.reference p x)=
        actualSpinOrientedAnnularNormalize (actualSpinAnnulusPhysicalFrameCovectors P e p (e x)) := by
  classical
  let U:=fun p=>actualSpinAnnularChartOverlap e (A.chart p)
  let T:=actualSpinAnnulusPhysicalFrameCovectors P e
  let R:=fun p y=>actualSpinOrientedAnnularNormalize (T p y)
  have mem (a b:OpenPartialHomeomorph M SpaceModel) (x:M) (ha:x∈a.source) (hb:x∈b.source):
      a x∈(actualSpinAnnularChartOverlap a b:Set SpaceModel):=
    ⟨a.map_source ha,by change a.symm (a x)∈b.source;rwa [a.left_inv ha]⟩
  have gd (p:M) (x:M) (hx:x∈e.source) (hp:x∈(A.chart p).source):
      DifferentiableAt ℝ (actualSpinAnnularForward e (A.chart p)) (e x):=
    ((fwd p _ (mem _ _ x hx hp)).contDiffAt ((U p).isOpen.mem_nhds (mem _ _ x hx hp))).differentiableAt (by simp)
  have idd (p:M) (x:M) (hx:x∈e.source) (hp:x∈(A.chart p).source):
      DifferentiableAt ℝ (actualSpinAnnularForward (A.chart p) e) (A.chart p x):=
    ((back p _ (mem _ _ x hp hx)).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds (mem _ _ x hp hx))).differentiableAt (by simp)
  have reg (p:M) (v:SpaceModel) (hv:v∈(U p:Set SpaceModel)):IsUnit (T p v).det:=by
    let x:=e.symm v
    have hx:x∈e.source:=e.map_target hv.1
    have hp:x∈(A.chart p).source:=hv.2
    have rv:e x=v:=e.right_inv hv.1
    have ids:=actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians e (A.chart p) x hx hp (gd p x hx hp) (idd p x hx hp)
    have dets:=congrArg Matrix.det ids.2
    rw [Matrix.det_mul,Matrix.det_one,rv] at dets
    have ju:IsUnit (actualSpinAnnularDerivative e (A.chart p) v).det:=by
      apply isUnit_iff_ne_zero.mpr
      intro z;rw [z,zero_mul] at dets;exact zero_ne_one dets
    change IsUnit (P.coframe p (A.chart p x)*actualSpinAnnularDerivative e (A.chart p) v).det
    rw [Matrix.det_mul]
    exact (P.actual_coframe_rank p _ ((A.chart p).map_source hp)).mul ju
  have ts (p:M) (i j:Ix3):ContDiffOn ℝ ∞ (fun y=>T p y i j) (U p):=by
    apply actual_native_spin_matrix_product_smooth _ _ _ _ _ i j
    · intro a b
      apply (P.coframeSmooth p a b).comp (fwd p)
      exact fun _ hy=>(A.chart p).map_source hy.2
    · exact actual_spin_the_real_annular_derivative_is_smooth_on_its_entire_true_native_domain e (A.chart p) (fwd p)
  have rot (p:M) (v:SpaceModel) (hv:v∈(U p:Set SpaceModel)):
      (R p v).transpose*R p v=1 ∧ (R p v).det=1:=
    actual_spin_the_true_annular_matrix_normalization_is_a_proper_orthogonal_matrix _ (reg p v hv)
  have lift (p:M):∃L:SpaceModel→NativeSpinQuaternion,
      ContDiffOn ℝ ∞ (fun y=>(L y).1) (U p) ∧ (∀i,ContDiffOn ℝ ∞ (fun y=>(L y).2 i) (U p)) ∧
      (∀y∈(U p:Set SpaceModel),ContinuousAt L y) ∧
      ∀y∈(U p:Set SpaceModel),nativeSpinQNorm (L y)=1 ∧ nativeSpinQMatrix (L y)=R p y:=by
    by_cases ne:(U p:Set SpaceModel).Nonempty
    · let _ : SimplyConnectedSpace (U p):=sc p ne
      obtain ⟨y,hy⟩:=ne
      obtain ⟨L,ls,lv,lq⟩:=actual_spin_SO3_smooth_lift_extends_in_its_real_domain (U p) ⟨y,hy⟩ (R p)
        (actual_spin_the_oriented_annular_normalization_is_smooth_at_every_invertible_physical_read (U p) (T p) (ts p) (reg p)) (rot p)
      refine ⟨L,ls,lv,?_,lq⟩
      intro z hz
      have n:=(U p).isOpen.mem_nhds hz
      exact (((ls z hz).contDiffAt n).continuousAt).prodMk (continuousAt_pi.mpr fun j=>((lv j z hz).contDiffAt n).continuousAt)
    · exact ⟨fun _=>0,contDiffOn_const,fun _=>contDiffOn_const,fun z hz=>False.elim (ne ⟨z,hz⟩),fun z hz=>False.elim (ne ⟨z,hz⟩)⟩
  choose L ls0 ls1 ls lq using lift
  let Q:=fun p x=>L p (e x)
  have ref (p x:M) (hx:x∈e.source) (hp:x∈(A.chart p).source):nativeSpinQMatrix (Q p x)=R p (e x):=(lq p _ (mem _ _ x hx hp)).2
  let C:ActualSpinLocalReadOfIndependentCollarFrame P:={
    window:=e.source
    op:=e.open_source
    reference:=Q
    continuous:=fun p x hx hp=>(ls p _ (mem _ _ x hx hp)).comp (e.continuousAt hx)
    unit:=fun p x hx hp=>(lq p _ (mem _ _ x hx hp)).1
    reads:=by
      intro p q x hx hp hq
      obtain ⟨tc,g,s⟩:=actual_spin_the_independent_annular_chart_has_a_single_metric_gram_and_one_oriented_determinant_on_all_overlapping_stars P e p q x hx hp hq (gd p x hx hp)
      rw [ref p x hx hp,ref q x hx hq]
      exact (actual_spin_normalization_commutes_with_the_actual_oriented_gauge_of_an_annular_frame _ _ _ tc g s).symm }
  exact ⟨C,L,rfl,fun _ _=>rfl,ls0,ls1,ref⟩

#print axioms actual_spin_the_global_physical_annular_chart_yields_smooth_native_quaternion_reads_and_their_exact_intrinsic_frame_matrices
end
end EMClassification.Tod3.SpinObstruction
