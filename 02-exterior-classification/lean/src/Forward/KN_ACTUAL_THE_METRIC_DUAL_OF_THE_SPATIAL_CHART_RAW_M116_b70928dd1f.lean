import integration_tod3.RestActualAtlasLapseCurrent
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SwitchedFlux Matrix
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000

theorem kn_actual_the_same_true_scalar_covector_read_against_a_physical_metric_and_vector_at_the_original_centers_is_the_true_covector_on_every_whole_native_chart
    {Y:Type*} [TopologicalSpace Y] (A:ActualSpatialMetricAtlas Y) (W:RestActualSpatialDivergenceField A)
    (φ k:Y→ℝ) (s:restActualSpatialWrittenSmooth A φ)
    (cent:∀x,normCutSpatialPartial (φ ∘ (A.chart x).symm) (A.chart x x)=
      k x • (A.metric x (A.chart x x)).mulVec (W.vector x (A.chart x x)).ofLp):
    ∀q y,y∈(A.chart q).target→normCutSpatialPartial (φ ∘ (A.chart q).symm) y=
      k ((A.chart q).symm y) • (A.metric q y).mulVec (W.vector q y).ofLp:=by
  have atPoint(q x:Y)(hx:x∈(A.chart q).source):
      normCutSpatialPartial (φ ∘ (A.chart q).symm) (A.chart q x)=
      k x • (A.metric q (A.chart q x)).mulVec (W.vector q (A.chart q x)).ofLp:=by
    let z:=A.chart q x
    let y:=A.chart x x
    let F:=A.transition q x
    let J:=actualSpatialJacobian F z
    let h:=A.metric x y
    let h':=A.metric q z
    let v:=φ ∘ (A.chart q).symm
    let w:=φ ∘ (A.chart x).symm
    have hx':x∈(A.chart q).source∩(A.chart x).source:=⟨hx,A.memSource x⟩
    have Y₀:y∈(A.chart x).target:=(A.chart x).map_source (A.memSource x)
    have fz:F z=y:=A.transition_reads hx
    have H:h'=J.transpose*h*J:=by
      have a:=A.metricTransition q x x hx'
      change h'=J.transpose*A.metric x (F z)*J at a
      rwa [fz] at a
    have germ:v=ᶠ[𝓝 z] w ∘ F:=by
      filter_upwards [actual_spatialAtlas_local_written_overlap A q x x hx'] with u hu
      change φ ((A.chart q).symm u)=φ ((A.chart x).symm (A.chart x ((A.chart q).symm u)))
      rw [(A.chart x).left_inv hu.2.2]
    have wd:DifferentiableAt ℝ w (F z):=by
      rw [fz]
      exact (((s x) y Y₀).contDiffAt ((A.chart x).open_target.mem_nhds Y₀)).differentiableAt (by simp)
    have pull:normCutSpatialPartial v z=J.transpose.mulVec (normCutSpatialPartial w y):=by
      funext i
      have a:=actual_spatial_chart_directional_chain F w z (A.transitionDiff q x x hx') wd i
      rw [fz] at a
      unfold normCutSpatialPartial
      rw [germ.fderiv_eq]
      exact a
    have vec:J.mulVec (W.vector q z).ofLp=(W.vector x y).ofLp:=by
      calc
        J.mulVec (W.vector q z).ofLp=(fderiv ℝ F z (W.vector q z)).ofLp:=
          actual_spatial_transfer_vector (fderiv ℝ F z) (W.vector q z)
        _=(W.vector x y).ofLp:=congrArg (fun a:SpaceModel=>a.ofLp) (W.changes q x x hx')
    calc
      normCutSpatialPartial v z=J.transpose.mulVec (normCutSpatialPartial w y):=pull
      _=k x • J.transpose.mulVec (h.mulVec (J.mulVec (W.vector q z).ofLp)):=by rw [vec,cent x,Matrix.mulVec_smul]
      _=k x • h'.mulVec (W.vector q z).ofLp:=by rw [H];simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  intro q y hy
  let x:=(A.chart q).symm y
  have eq:A.chart q x=y:=(A.chart q).right_inv hy
  simpa only [eq] using atPoint q x ((A.chart q).map_target hy)

theorem kn_actual_the_original_two_Killing_scalar_covectors_of_a_positive_lapse_fix_one_genuine_Maxwell_covector_on_all_targets_without_any_independently_supplied_one_form
    {Y:Type*} [TopologicalSpace Y] (A:ActualSpatialMetricAtlas Y) (W:RestActualSpatialDivergenceField A)
    (p N:Y→ℝ) (ps:restActualSpatialWrittenSmooth A p) (ns:restActualSpatialWrittenSmooth A N)
    (np:∀x,0<N x)
    (pc:∀x,normCutSpatialPartial (p ∘ (A.chart x).symm) (A.chart x x)=
      N x • (A.metric x (A.chart x x)).mulVec (W.vector x (A.chart x x)).ofLp)
    (nc:∀x,normCutSpatialPartial (N ∘ (A.chart x).symm) (A.chart x x)=
      p x • (A.metric x (A.chart x x)).mulVec (W.vector x (A.chart x x)).ofLp):
    let α:=fun (q:Y) (y:SpaceModel)=>(N ((A.chart q).symm y))⁻¹ • fderiv ℝ (p ∘ (A.chart q).symm) y
    (∀q y,y∈(A.chart q).target→HasFDerivAt (p ∘ (A.chart q).symm) (N ((A.chart q).symm y) • α q y) y) ∧
    (∀q y,y∈(A.chart q).target→HasFDerivAt (N ∘ (A.chart q).symm) (p ((A.chart q).symm y) • α q y) y) ∧
    ∀q y,y∈(A.chart q).target→∀i:Ix3,α q y (endUnitAxis i)=∑j:Ix3,A.metric q y i j*W.vector q y j:=by
  intro α
  have P:=kn_actual_the_same_true_scalar_covector_read_against_a_physical_metric_and_vector_at_the_original_centers_is_the_true_covector_on_every_whole_native_chart A W p N ps pc
  have L:=kn_actual_the_same_true_scalar_covector_read_against_a_physical_metric_and_vector_at_the_original_centers_is_the_true_covector_on_every_whole_native_chart A W N p ns nc
  have al(q:Y)(y:SpaceModel)(hy:y∈(A.chart q).target)(i:Ix3):α q y (endUnitAxis i)=∑j:Ix3,A.metric q y i j*W.vector q y j:=by
    let x:=(A.chart q).symm y
    have f:=congrFun (P q y hy) i
    change normCutSpatialPartial (p ∘ (A.chart q).symm) y i=N x*((A.metric q y).mulVec (W.vector q y).ofLp i) at f
    change (N x)⁻¹ * normCutSpatialPartial (p ∘ (A.chart q).symm) y i=_
    rw [f,←mul_assoc,inv_mul_cancel₀ (np x).ne',one_mul]
    rfl
  refine ⟨?_,?_,al⟩
  · intro q y hy
    let x:=(A.chart q).symm y
    change HasFDerivAt _ (N x • ((N x)⁻¹ • _)) y
    rw [smul_smul,mul_inv_cancel₀ (np x).ne',one_smul]
    exact (((ps q) y hy).contDiffAt ((A.chart q).open_target.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
  · intro q y hy
    let x:=(A.chart q).symm y
    let a:=fderiv ℝ (N ∘ (A.chart q).symm) y
    let b:=p x • α q y
    have eq(i:Ix3):a (endUnitAxis i)=b (endUnitAxis i):=by
      have h:=congrFun (L q y hy) i
      rw [show b (endUnitAxis i)=p x*α q y (endUnitAxis i) from rfl,al q y hy i]
      exact h
    have allE:a=b:=by
      ext v
      rw [←sum_smul_endUnitAxis v,map_sum,map_sum]
      exact Finset.sum_congr rfl (fun i _=>by rw [map_smul,map_smul,eq i])
    have diff:=(((ns q) y hy).contDiffAt ((A.chart q).open_target.mem_nhds hy)).differentiableAt (by simp)
    change HasFDerivAt _ b y
    rw [←allE]
    exact diff.hasFDerivAt
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_true_scalar_covector_read_against_a_physical_metric_and_vector_at_the_original_centers_is_the_true_covector_on_every_whole_native_chart
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_two_Killing_scalar_covectors_of_a_positive_lapse_fix_one_genuine_Maxwell_covector_on_all_targets_without_any_independently_supplied_one_form
