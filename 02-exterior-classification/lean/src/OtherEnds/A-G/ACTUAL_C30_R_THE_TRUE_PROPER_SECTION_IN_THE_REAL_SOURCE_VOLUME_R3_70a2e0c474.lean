import TOD4_CORNER_ACTUAL_S1_ACTUAL_TARGET_BUMP_MOVE_R4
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

open Tod4 Tod3.SpinClifford Tod3.RestHarmonic MeasureTheory
/-- The same original proper projection keeps every compactly supported top
test (including its moved or recharted versions) integrable in the true source
volume. No generic density or test-integrability hypothesis is needed. -/
theorem originalSection_the_actual_local_signed_pullback_of_every_continuous_compact_top_density_in_a_true_quotient_chart_is_continuous_and_integrable_in_the_original_source_volume
    {X Q:Type*}[TopologicalSpace X][T2Space X][MeasurableSpace X][BorelSpace X]
    [SecondCountableTopology X][LocallyCompactSpace X][Nonempty X][TopologicalSpace Q]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(pp:IsProperMap π)(pc:Continuous π)
    (e:OpenPartialHomeomorph Q SpaceModel)
    (cd:∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e∘π) p)
      (actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) p))
    (sg:∀p q x,x∈(A.chart p).source∩(A.chart q).source→0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (f:SpaceModel→ℝ)(fc:Continuous f)(K:Set SpaceModel)(kc:IsCompact K)(kt:K⊆e.target)
    (off:∀x∉K,f x=0):
    let d:=actualOriginalProjectionLocalSignedScalar A π e f
    Continuous d∧HasCompactSupport d∧Integrable d A.volume:=by
  classical
  intro d
  let O:=π ⁻¹' e.source
  let L:=π ⁻¹' (e.symm '' K)
  have op:IsOpen O:=e.open_source.preimage pc
  obtain ⟨lc,lO,belongs⟩:=actualOriginalProjection_true_target_chart_compact_support_lifts_to_same_source π pp e K kc kt
  change IsCompact L at lc
  have far(z:X)(lz:z∉L):d z=0:=by
    by_cases mem:z∈O
    · have miss:e (π z)∉K:=fun xk=>lz ((belongs z).mpr ⟨mem,xk⟩)
      have here:actualOriginalProjectionWriting A (e∘π) z (A.chart z z)=e (π z):=by
        change e (π ((A.chart z).symm ((A.chart z) z)))=_
        rw [(A.chart z).left_inv (A.memSource z)]
      change O.indicator (actualOriginalProjectionGlobalSignedScalar A (e∘π) f) z=0
      rw [indicator_of_mem mem]
      unfold actualOriginalProjectionGlobalSignedScalar actualOriginalSignedPiolaScalar
      rw [here,off _ miss,mul_zero,zero_div]
    · exact indicator_of_notMem mem _
  have smooth:Continuous d:=by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases source:z∈O
    · let a:=A.chart z
      let W:=actualOriginalLocalProjectionChartDomain A O z
      let b:=actualOriginalSignedPiolaScalar (A.metric z) (actualOriginalProjectionWriting A (e∘π) z) f
      have aw:z∈a.source:=A.memSource z
      have w:a z∈W:=⟨a.map_source aw,by change a.symm (a z)∈O;rwa [a.left_inv aw]⟩
      have wo:IsOpen W:=actualOriginalLocalProjectionChartDomain_open A O op z
      have subset:W⊆a.target:=inter_subset_left
      have cont:ContinuousAt b (a z):=
        (actualOriginalProjection_local_signed_scalar_is_continuousOn W wo _ _
          (fun i j=>(A.metricSmooth z i j).mono subset) (fun y h=>A.metricPositive z y (subset h)) (cd z) f fc).continuousAt (wo.mem_nhds w)
      have comp:ContinuousAt (b∘a) z:=cont.comp (a.continuousOn.continuousAt (a.open_source.mem_nhds aw))
      have read:d=ᶠ[𝓝 z] b∘a:=by
        filter_upwards [op.eventually_mem source,a.open_source.eventually_mem aw] with y yo ya
        have ay:=A.memSource y
        let V:=actualOriginalLocalProjectionChartDomain A O y
        have q:(A.chart y) y∈V:=⟨(A.chart y).map_source ay,by change (A.chart y).symm ((A.chart y) y)∈O;rwa [(A.chart y).left_inv ay]⟩
        have vo:IsOpen V:=actualOriginalLocalProjectionChartDomain_open A O op y
        have dy:=((cd y _ q).contDiffAt (vo.mem_nhds q)).differentiableAt (by simp)
        have inner: y∈(A.chart z).source∩(A.chart y).source:=⟨ya,ay⟩
        have eq:=(actualOriginalProjection_native_signed_current_on_local_overlap A (e∘π)
          (fun _:SpaceModel=>(0:Tangent)) f z y y inner dy (sg z y y inner)).2
        change O.indicator (actualOriginalProjectionGlobalSignedScalar A (e∘π) f) y=b (a y)
        rw [indicator_of_mem yo]
        exact eq.symm
      exact comp.congr read.symm
    · have miss:z∉L:=fun h=>source (lO h)
      have eq:d=ᶠ[𝓝 z] fun _=>0:=(lc.isClosed.isOpen_compl.eventually_mem miss).mono (fun y hy=>far y hy)
      exact (show ContinuousAt (fun _:X=>(0:ℝ)) z from continuousAt_const).congr eq.symm
  have support:HasCompactSupport d:=by
    change IsCompact (closure (Function.support d))
    apply lc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ lc.isClosed
    intro x hx
    by_contra miss
    exact hx (far x miss)
  let _ : IsLocallyFiniteMeasure A.volume:=A.volume_locallyFinite
  exact ⟨smooth,support,smooth.integrable_of_hasCompactSupport support⟩
end
end EMClassification
#print axioms EMClassification.originalSection_the_actual_local_signed_pullback_of_every_continuous_compact_top_density_in_a_true_quotient_chart_is_continuous_and_integrable_in_the_original_source_volume
