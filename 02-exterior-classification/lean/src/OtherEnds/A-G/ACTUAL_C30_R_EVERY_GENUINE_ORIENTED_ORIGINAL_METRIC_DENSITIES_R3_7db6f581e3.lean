import integration_tod3.RestActualSpatialClosedTwoVector
import TOD4_CORNER_ACTUAL_S1_SIGNED_TARGET_OVERLAP_TOP_FORM_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4 Tod3.SpinClifford Tod3.RestHarmonic Matrix
open scoped BigOperators
/-- Reorient real coordinate charts, not formal density variables. A sign from the original
oriented spacetime may change between patches, or even between components of one
old patch. The old sign germ at its own center determines a smaller room, where
the coordinate change is the isometry x↦±x. In dimension three this changes
its orientation by that same sign. Hence all new overlaps have positive Jacobian,
even if the supplied physical chart atlas did not. -/
theorem originalSection_each_true_spatial_metric_atlas_with_the_actual_spacetime_orientation_has_a_genuine_positive_atlas_with_the_same_physical_metric_coefficients_at_corresponding_points
    {Q:Type*}[TopologicalSpace Q](A:ActualSpatialMetricAtlas Q)
    (sg:Q→SpaceModel→ℝ)
    (one:∀p y,y∈(A.chart p).target→sg p y*sg p y=1)
    (loc:∀p y,y∈(A.chart p).target→sg p=ᶠ[𝓝 y] fun _=>sg p y)
    (law:∀p q x,x∈(A.chart p).source∩(A.chart q).source→
       sg p (A.chart p x)*(actualSpatialJacobian (A.transition p q) (A.chart p x)).det=
          sg q (A.chart q x)* |(actualSpatialJacobian (A.transition p q) (A.chart p x)).det|):
    let s:=fun p:Q=>sg p (A.chart p p)
    ∃A':ActualSpatialMetricAtlas Q,(∀p,(A'.chart p).source⊆(A.chart p).source) ∧
       (∀p x,A'.chart p x=s p • A.chart p x) ∧
       (∀p y,(A'.chart p).symm y=(A.chart p).symm (s p • y)) ∧
       (∀p y,A'.metric p y=A.metric p (s p • y)) ∧
       (∀p q x,x∈(A'.chart p).source∩(A'.chart q).source→
         (actualSpatialJacobian (A'.transition p q) (A'.chart p x)).det=
            |(actualSpatialJacobian (A.transition p q) (A.chart p x)).det|) ∧
       (∀p q x,x∈(A'.chart p).source∩(A'.chart q).source→0<(actualSpatialJacobian (A'.transition p q) (A'.chart p x)).det):=by
  classical
  intro s
  have unit(p:Q):s p*s p=1:=one p _ ((A.chart p).map_source (A.memSource p))
  have double(p:Q)(v:SpaceModel):s p • (s p • v)=v:=by rw [smul_smul,unit,one_smul]
  let Hm:=fun p:Q=> (show SpaceModel≃ₜSpaceModel from
    {toFun:=fun z=>s p • z,invFun:=fun z=>s p • z,left_inv:=double p,right_inv:=double p,
     continuous_toFun:=(s p • ContinuousLinearMap.id ℝ SpaceModel:SpaceModel→L[ℝ]SpaceModel).continuous,
     continuous_invFun:=(s p • ContinuousLinearMap.id ℝ SpaceModel:SpaceModel→L[ℝ]SpaceModel).continuous})
  have patches(p:Q):∃W:Set Q,IsOpen W∧p∈W∧W⊆(A.chart p).source∧∀x∈W,sg p (A.chart p x)=s p:=by
    let c:=A.chart p
    have cp:p∈c.source:=A.memSource p
    have h:∀ᶠ x in 𝓝 p,x∈c.source ∧ sg p (c x)=s p:=by
      filter_upwards [c.open_source.eventually_mem cp,(c.continuousOn.continuousAt (c.open_source.mem_nhds cp)).tendsto.eventually
        (loc p (c p) (c.map_source cp))] with x a b
      exact ⟨a,b⟩
    obtain ⟨W,hs,wo,wp⟩:=_root_.mem_nhds_iff.mp h
    exact ⟨W,wo,wp,fun x hx=>(hs hx).1,fun x hx=>(hs hx).2⟩
  choose W wo wp wa sign using patches
  let c:=fun p:Q=>((A.chart p).restrOpen (W p) (wo p)).trans (Hm p).toOpenPartialHomeomorph
  have csrc(p:Q):(c p).source⊆(A.chart p).source:=fun _ h=>h.1.1
  have room(p:Q):(c p).source⊆W p:=fun _ h=>h.1.2
  have center(p:Q):p∈(c p).source:=⟨⟨A.memSource p,wp p⟩,mem_univ _⟩
  have fw(p x:Q):c p x=s p • (A.chart p) x:=rfl
  have back(p:Q)(y:SpaceModel):(c p).symm y=(A.chart p).symm (s p • y):=rfl
  have target(p:Q)(y:SpaceModel)(hy:y∈(c p).target):s p • y∈(A.chart p).target:=by
    have got:=(c p).right_inv hy
    have h:=congrArg (fun v:SpaceModel=>s p • v) got
    rw [fw,double] at h
    exact h ▸ (A.chart p).map_source (csrc p ((c p).map_target hy))
  let L:=fun p:Q=>(s p • ContinuousLinearMap.id ℝ SpaceModel:SpaceModel→L[ℝ]SpaceModel)
  let U:=fun p q:Q=>fun w:SpaceModel=>(c q) ((c p).symm w)
  have uf(p q:Q):U p q=(L q)∘(A.transition p q)∘(L p):=rfl
  have undo(p x:Q):L p (c p x)=A.chart p x:=double p ((A.chart p) x)
  have whole(p q x:Q)(hx:x∈(c p).source∩(c q).source):
      DifferentiableAt ℝ (U p q) (c p x) ∧ actualSpatialJacobian (U p q) (c p x)=
        (s p*s q) • actualSpatialJacobian (A.transition p q) (A.chart p x):=by
    have both:x∈(A.chart p).source∩(A.chart q).source:=⟨csrc p hx.1,csrc q hx.2⟩
    have d:=A.transitionDiff p q x both
    have d':HasFDerivAt (A.transition p q) (fderiv ℝ (A.transition p q) (A.chart p x)) (L p (c p x)):=by
      rw [undo];exact d.hasFDerivAt
    have jet:=((L q).hasFDerivAt.comp _ (d'.comp _ (L p).hasFDerivAt))
    rw [uf]
    refine ⟨jet.differentiableAt,?_⟩
    ext i j
    change actualSpatialTransferMatrix _ i j=((s p*s q) • actualSpatialJacobian (A.transition p q) (A.chart p x)) i j
    rw [actual_spatial_transfer_axis,jet.fderiv,Matrix.smul_apply]
    change (s q • (fderiv ℝ (A.transition p q) (A.chart p x) (s p • endUnitAxis j))) i=
      (s p*s q)*(actualSpatialJacobian (A.transition p q) (A.chart p x)) i j
    rw [map_smul,smul_smul]
    change (s q*s p)*(fderiv ℝ (A.transition p q) (A.chart p x) (endUnitAxis j)) i=_
    rw [actualSpatialJacobian,actual_spatial_transfer_axis,mul_comm (s q) (s p)]
  let h:=fun p:Q=>fun y:SpaceModel=>A.metric p (L p y)
  have metric(p q x:Q)(hx:x∈(c p).source∩(c q).source):
      h p (c p x)=actualNativeSpatialMetricPull (h q) (U p q) (c p x):=by
    let J:=actualSpatialJacobian (A.transition p q) (A.chart p x)
    have both:x∈(A.chart p).source∩(A.chart q).source:=⟨csrc p hx.1,csrc q hx.2⟩
    have old:=A.metricTransition p q x both
    change A.metric p (A.chart p x)=J.transpose*A.metric q (A.transition p q (A.chart p x))*J at old
    rw [A.transition_reads (q:=q) both.1] at old
    have v0:U p q (c p x)=c q x:=congrArg (c q) ((c p).left_inv hx.1)
    change A.metric p (L p (c p x))=(actualSpatialJacobian (U p q) (c p x)).transpose * A.metric q (L q (U p q (c p x))) * actualSpatialJacobian (U p q) (c p x)
    rw [undo,v0,undo,(whole p q x hx).2]
    have ss:(s p*s q)*(s p*s q)=1:=by calc
      _=(s p*s p)*(s q*s q):=by ring
      _=1:=by rw [unit,unit,mul_one]
    simpa only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,ss,one_smul] using old
  let B:ActualSpatialMetricAtlas Q:=
    {chart:=c,memSource:=center,metric:=h,
     metricPositive:=fun p y hy=>A.metricPositive p _ (target p y hy),
     metricSmooth:=fun p i j=>(A.metricSmooth p i j).comp (L p).contDiff.contDiffOn (fun y hy=>target p y hy),
     transitionDiff:=fun p q x hx=>(whole p q x hx).1,metricTransition:=metric}
  have signed(p q x:Q)(hx:x∈(c p).source∩(c q).source):
      (actualSpatialJacobian (U p q) (c p x)).det= |(actualSpatialJacobian (A.transition p q) (A.chart p x)).det|:=by
    let J:=actualSpatialJacobian (A.transition p q) (A.chart p x)
    have both:x∈(A.chart p).source∩(A.chart q).source:=⟨csrc p hx.1,csrc q hx.2⟩
    have rule:=law p q x both
    rw [sign p x (room p hx.1),sign q x (room q hx.2)] at rule
    have sing(p:Q):s p^3=s p:=by calc
      _=(s p*s p)*s p:=by ring
      _=s p:=by rw [unit,one_mul]
    calc
      _=(s p*s q)^3*J.det:=by
        simpa only [J,Matrix.det_smul,Fintype.card_fin] using congrArg Matrix.det (whole p q x hx).2
      _=s q*(s p*J.det):=by rw [mul_pow,sing,sing];ring
      _=s q*(s q* |J.det|):=by rw [rule]
      _= |J.det|:=by rw [←mul_assoc,unit,one_mul]
  refine ⟨B,csrc,fw,back,fun _ _=>rfl,signed,?_⟩
  intro p q x hx
  have both:x∈(A.chart p).source∩(A.chart q).source:=⟨csrc p hx.1,csrc q hx.2⟩
  rw [show (actualSpatialJacobian (B.transition p q) (B.chart p x)).det= |(actualSpatialJacobian (A.transition p q) (A.chart p x)).det| from signed p q x hx]
  apply abs_pos.mpr
  intro zero
  have old:=A.metricTransition p q x both
  have fail: (A.metric p (A.chart p x)).det=0:=by
    rw [old]
    change ((actualSpatialJacobian (A.transition p q) (A.chart p x)).transpose*A.metric q (A.transition p q (A.chart p x))*actualSpatialJacobian (A.transition p q) (A.chart p x)).det=0
    rw [Matrix.det_mul,zero,mul_zero]
  exact (A.metricPositive p _ ((A.chart p).map_source both.1)).ne' fail
end
end EMClassification
#print axioms EMClassification.originalSection_each_true_spatial_metric_atlas_with_the_actual_spacetime_orientation_has_a_genuine_positive_atlas_with_the_same_physical_metric_coefficients_at_corresponding_points
