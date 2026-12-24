import TOD4_CORNER_ACTUAL_S1_SIGNED_TARGET_OVERLAP_TOP_FORM_R2
import NULL_AREA_PROJECTED_DET_REGULARITY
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

open Tod4 Tod3.SpinClifford Tod3.RestHarmonic Matrix MeasureTheory
open scoped BigOperators

private theorem actualTestOverlapDetSmooth {F:SpaceModel→SpaceModel} {x:SpaceModel}
    (sm:ContDiffAt ℝ ∞ F x):ContDiffAt ℝ ∞ (fun z=>(actualSpatialJacobian F z).det) x:=by
  apply nullArea_matrix_det_contDiffAt
  intro i j
  let e:SpaceModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) i
  have ev:ContDiffAt ℝ ∞ (fun z=>fderiv ℝ F z (endUnitAxis j)) x:=
    (sm.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have same:(fun z=>(actualSpatialJacobian F z) i j)=(fun z=>e (fderiv ℝ F z (endUnitAxis j))):=
    funext (fun z=>actual_spatial_transfer_axis (fderiv ℝ F z) i j)
  rw [same]
  exact ContDiffAt.comp (f:=fun z=>fderiv ℝ F z (endUnitAxis j)) (g:=e) x e.contDiff.contDiffAt ev

/-- Rechart an arbitrary compact support using the actual target overlap. Its
image in the receiving coordinates, with the *true* Jacobian, is compactly
supported and globally smooth by zero extension. No transversal assumption
on the orbit projection occurs in either of the two integral identities. -/
theorem originalSection_arbitrary_compact_top_density_moves_across_two_true_orbit_charts_with_the_same_target_integral_and_the_same_pointwise_signed_source_scalar
    {X Q:Type*}[TopologicalSpace X][TopologicalSpace Q]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(pc:Continuous π)
    (e d:OpenPartialHomeomorph Q SpaceModel)(f:SpaceModel→ℝ)(fs:ContDiff ℝ ∞ f)
    (K:Set SpaceModel)(kc:IsCompact K)(off:∀x∉K,f x=0):
    let T:=e.symm.trans d
    K⊆T.target→ContDiffOn ℝ ∞ T T.source→(∀x∈T.source,0<(actualSpatialJacobian T x).det)→
    (∀x,π x∈e.source→π x∈d.source→DifferentiableAt ℝ (actualOriginalProjectionWriting A (e∘π) x) (A.chart x x))→
    ∃ (g:SpaceModel→ℝ)(S:Set SpaceModel),S=T.symm '' K∧IsCompact S∧S⊆T.source∧ContDiff ℝ ∞ g∧(∀z∉S,g z=0)∧
       (∀z∈T.source,g z=(actualSpatialJacobian T z).det*f (T z))∧
       (∫z,g z)=(∫z,f z) ∧ actualOriginalProjectionLocalSignedScalar A π e g=actualOriginalProjectionLocalSignedScalar A π d f:=by
  classical
  intro T kt ts positive written
  let S:=T.symm '' K
  have sc:IsCompact S:=kc.image_of_continuousOn (T.symm.continuousOn.mono kt)
  have ss:S⊆T.source:=by rintro _ ⟨w,wk,rfl⟩;exact T.map_target (kt wk)
  let h:=fun x:SpaceModel=>(actualSpatialJacobian T x).det*f (T x)
  let g:=T.source.indicator h
  have ing(x:SpaceModel)(hx:x∈T.source):g x=h x:=indicator_of_mem hx _
  have out(x:SpaceModel)(hx:x∉S):g x=0:=by
    by_cases mem:x∈T.source
    · have miss:T x∉K:=fun hk=>hx ⟨T x,hk,T.left_inv mem⟩
      rw [ing x mem]
      change _*f (T x)=0
      rw [off _ miss,mul_zero]
    · exact indicator_of_notMem mem _
  have gs:ContDiff ℝ ∞ g:=by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases inside:x∈T.source
    · have tc:ContDiffAt ℝ ∞ T x:=(ts x inside).contDiffAt (T.open_source.mem_nhds inside)
      have hc:ContDiffAt ℝ ∞ h x:=(actualTestOverlapDetSmooth tc).mul (fs.contDiffAt.comp x tc)
      exact hc.congr_of_eventuallyEq ((T.open_source.eventually_mem inside).mono (fun z hz=>ing z hz))
    · have xS:x∉S:=fun z=>inside (ss z)
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        ((sc.isClosed.isOpen_compl.eventually_mem xS).mono (fun z hz=>out z hz))
  have full:T '' T.source=T.target:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact T.map_source hx
    · intro yT
      exact ⟨T.symm y,T.map_target yT,T.right_inv yT⟩
  have hf:∀x∈T.source,HasFDerivWithinAt T (fderiv ℝ T x) T.source x:=fun x hx=>
    (((ts x hx).contDiffAt (T.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have area:=(rayFlux_chart_area_change volume T.open_source.measurableSet hf T.injOn f).2
  rw [full] at area
  have signed:(∫x,g x)=∫y,f y:=by
    calc
      _=∫x in T.source,h x:=integral_indicator T.open_source.measurableSet
      _=∫x in T.source, |(fderiv ℝ T x).det| * f (T x):=by
        apply setIntegral_congr_fun T.open_source.measurableSet
        intro x hx
        dsimp only [h]
        rw [←actual_spatial_transfer_det]
        have price:0<(actualSpatialTransferMatrix (fderiv ℝ T x)).det:=positive x hx
        exact congrArg (fun b:ℝ=>b*f (T x)) (abs_of_pos price).symm
      _=∫x in T.target,f x:=area.symm
      _=∫x,f x:=by
        rw [←integral_indicator T.open_target.measurableSet]
        congr 1
        funext y
        by_cases yt:y∈T.target
        · exact indicator_of_mem yt _
        · rw [indicator_of_notMem yt,off _ (fun hy=>yt (kt hy))]
  have both(x:X)(xe:π x∈e.source)(xd:π x∈d.source):e (π x)∈T.source:=by
    refine ⟨e.map_source xe,?_⟩
    change e.symm (e (π x))∈d.source
    rwa [e.left_inv xe]
  refine ⟨g,S,rfl,sc,ss,gs,out,ing,signed,?_⟩
  apply actualOriginalProjection_same_target_top_form_reads_same_signed_current A π pc e d g f written
  · intro x xe xd
    have q:=both x xe xd
    exact ((ts _ q).contDiffAt (T.open_source.mem_nhds q)).differentiableAt (by simp)
  · intro x xe xd
    rw [ing _ (both x xe xd)]
    exact congrArg (fun q:Q=>(actualSpatialJacobian (d∘e.symm) (e (π x))).det*f (d q)) (e.left_inv xe)
  · intro x xe xd
    apply out
    intro hit
    have q:=ss hit
    have target:e.symm (e (π x))∈d.source:=q.2
    rw [e.left_inv xe] at target
    exact xd target
  · intro x xd xe
    apply off
    intro hit
    have q:=kt hit
    have target:d.symm (d (π x))∈e.source:=q.2
    rw [d.left_inv xd] at target
    exact xe target
end
end EMClassification
#print axioms EMClassification.originalSection_arbitrary_compact_top_density_moves_across_two_true_orbit_charts_with_the_same_target_integral_and_the_same_pointwise_signed_source_scalar
