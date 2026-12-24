import C30RTod5TheOneCofinalCompactDoubleCarriesItsActualHarmonicRindlerAndExtremeCapsInTheirOriginalAnglesAndTrueRadialUnitsR6

namespace EMClassification.Tod4
open Set Function Filter Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

variable {M S E T I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [NormedAddCommGroup E][NormedSpace ℝ E][Fintype I]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 {K:Set (C30RBase H)}{d:K→ℝ}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
 {L:(ℝ×E)≃L[ℝ]SpaceModel}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}


set_option maxHeartbeats 0 in
/-- The additional exterior Cartesian coordinate needs no separate
smoothness assumption on the double. On each real signed page its
read and its inverse are exactly the registered old harmonic chart
against the same original quotient chart. -/
theorem c30rTod5_the_real_harmonic_cartesian_chart_and_every_original_signed_page_chart_have_their_exact_two_smooth_transition_germs
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {S₀:Set ℝ}
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R S₀)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (e:OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel)
    (fwd:∀x∈e.source,x.val.2.val∈k.source ∧ e x=k x.val.2.val)
    (b:Bool)(q:C30RBase H)(x:ActualFillingDouble d)(xe:x∈e.source):
    letI:=H.actualOrbitChartedSpace
    let C:=A.closedWrittenDoubleCover.repackNative L
    let h:=C.chart (.inl (b,q))
    let i:=extChartAt CutModel q
    x∈h.source→
    ContMDiffOn CutModel CutModel ∞ k k.source→
    ContMDiffOn CutModel CutModel ∞ k.symm k.target→
    (e∘h.symm=ᶠ[𝓝 (h x)] k∘i.symm) ∧
    (h∘e.symm=ᶠ[𝓝 (e x)] i∘k.symm) ∧
    ContDiffAt ℝ ∞ (e∘h.symm) (h x) ∧ ContDiffAt ℝ ∞ (h∘e.symm) (e x):=by
  letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold
  intro C h i xs ks ki
  have read(x:ActualFillingDouble d)(H:x∈h.source):x.val.2.val∈i.source ∧ h x=i x.val.2.val:=by
    have X:x∈(A.writtenDoubleChart (.inl (b,q))).source:=by
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (b,q))).source at H
      rwa [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (b,q))] at H
    exact W.native q x.val.2 X.1
  have xk:=fwd x xe
  have xi:=read x xs
  have forward: e∘h.symm=ᶠ[𝓝 (h x)] k∘i.symm:=by
    let V:=h.target∩h.symm ⁻¹' e.source
    have o:IsOpen V:=h.continuousOn_symm.isOpen_inter_preimage h.open_target e.open_source
    have atV:h x∈V:=⟨h.map_source xs,by change h.symm (h x)∈e.source;rw [h.left_inv xs];exact xe⟩
    filter_upwards [o.eventually_mem atV] with v vv
    let y:=h.symm v
    have ys:y∈h.source:=h.map_target vv.1
    have a:=read y ys
    have eq:=h.right_inv vv.1
    change h y=v at eq
    have it: i.symm v=y.val.2.val:=by rw [←eq,a.2,i.left_inv a.1]
    change e y=k (i.symm v)
    rw [(fwd y vv.2).2,it]
  have backward: h∘e.symm=ᶠ[𝓝 (e x)] i∘k.symm:=by
    let V:=e.target∩e.symm ⁻¹' h.source
    have o:IsOpen V:=e.continuousOn_symm.isOpen_inter_preimage e.open_target h.open_source
    have atV:e x∈V:=⟨e.map_source xe,by change e.symm (e x)∈h.source;rw [e.left_inv xe];exact xs⟩
    filter_upwards [o.eventually_mem atV] with v vv
    let y:=e.symm v
    have ys:y∈e.source:=e.map_target vv.1
    have a:=fwd y ys
    have c:=read y vv.2
    have eq:=e.right_inv vv.1
    change e y=v at eq
    have it:k.symm v=y.val.2.val:=by rw [←eq,a.2,k.left_inv a.1]
    change h y=i (k.symm v)
    rw [c.2,it]
  have ik:ContMDiffAt CutModel CutModel ∞ k x.val.2.val:=
    ks.contMDiffAt (k.open_source.mem_nhds xk.1)
  have ik':ContMDiffAt CutModel CutModel ∞ k.symm (e x):=by
    rw [xk.2]
    exact ki.contMDiffAt (k.open_target.mem_nhds (k.map_source xk.1))
  have ii:ContMDiffAt CutModel CutModel ∞ i x.val.2.val:=
    contMDiffAt_extChartAt' (by simpa only [i,extChartAt_source] using xi.1)
  have ii':ContMDiffAt CutModel CutModel ∞ i.symm (h x):=by
    rw [xi.2]
    have m:i x.val.2.val∈i.target:=i.map_source xi.1
    exact (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds m)
  have df:ContMDiffAt CutModel CutModel ∞ (k∘i.symm) (h x):=by
    have t:i.symm (h x)=x.val.2.val:=by rw [xi.2,i.left_inv xi.1]
    exact (show ContMDiffAt CutModel CutModel ∞ k (i.symm (h x)) by rw [t];exact ik).comp _ ii'
  have dr:ContMDiffAt CutModel CutModel ∞ (i∘k.symm) (e x):=by
    have t:k.symm (e x)=x.val.2.val:=by rw [xk.2,k.left_inv xk.1]
    exact (show ContMDiffAt CutModel CutModel ∞ i (k.symm (e x)) by rw [t];exact ii).comp _ ik'
  exact ⟨forward,backward,(contMDiffAt_iff_contDiffAt.mp df).congr_of_eventuallyEq forward,
    (contMDiffAt_iff_contDiffAt.mp dr).congr_of_eventuallyEq backward⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_harmonic_cartesian_chart_and_every_original_signed_page_chart_have_their_exact_two_smooth_transition_germs
