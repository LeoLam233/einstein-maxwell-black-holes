import TOD6_HORIZON_ACTUAL_CUT_SPACELIKE_CHART_VARIATION_R5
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

theorem ClassificationInput.other_end_actual_original_spacelike_cut_owns_its_same_regular_written_chart_and_the_exact_local_range_in_every_source_neighborhood
    (H:ClassificationInput (M:=M) (S:=S)) (x:S):
    let p:=H.cut.inclusion x
    let e:=extChartAt CutModel x
    let d:=extChartAt STModel p
    let c:=fun z:SpaceModel => d (H.cut.inclusion (e.symm z))
    c (e x)=d p ∧ ContDiffAt ℝ ∞ c (e x) ∧
      (∀ v:SpaceModel,v≠0 → 0<chartB (coordTensor H.g p) (d p) (fderiv ℝ c (e x) v) (fderiv ℝ c (e x) v)) ∧
      (∀ᶠ z in 𝓝 (e x),d.symm (c z)∈range H.cut.inclusion) ∧
      ∀ U∈𝓝 (e x),∀ᶠ z in 𝓝 (d p),d.symm z∈range H.cut.inclusion → z∈c '' U:=by
  let p:=H.cut.inclusion x
  let e:=extChartAt CutModel x
  let d:=extChartAt STModel p
  let c:=fun z:SpaceModel=>d (H.cut.inclusion (e.symm z))
  have hx:x∈e.source:=mem_extChartAt_source _
  have hp:p∈d.source:=mem_extChartAt_source _
  have hai:e.symm (e x)=x:=e.left_inv hx
  have hs:p=H.cut.inclusion (e.symm (e x)):=by rw [hai]
  have hdI:ContMDiffAt 𝓘(ℝ,SpaceModel) CutModel ∞ e.symm (e x):=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds (e.map_source hx))
  have hdD:ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ d p:=
    (contMDiffOn_extChartAt (I:=STModel) (x:=p) (n:=∞)).contMDiffAt (by simpa only [extChartAt_source] using (isOpen_extChartAt_source p).mem_nhds hp)
  have HC:ContMDiffAt CutModel STModel ∞ H.cut.inclusion (e.symm (e x)):=H.cut.smooth.contMDiffAt
  have cc:ContDiffAt ℝ ∞ c (e x):=contMDiffAt_iff_contDiffAt.mp ((hs ▸ hdD).comp (e x) (HC.comp (e x) hdI))
  let J:SpaceModel→L[ℝ]SpaceTimeModel:=mfderiv CutModel STModel H.cut.inclusion x
  have hw:HasFDerivWithinAt c J (range CutModel) (e x):=(H.cut.smooth.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hRange:range CutModel=(univ:Set SpaceModel):=by simp [CutModel]
  have hJ:HasFDerivAt c J (e x):=hasFDerivWithinAt_univ.mp (hRange ▸ hw)
  have di:ContinuousAt d.symm (d p):=(continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (d.map_source hp))
  have ch:ContinuousAt e x:=(continuousOn_extChartAt x).continuousAt ((isOpen_extChartAt_source x).mem_nhds hx)
  have cCut:ContinuousAt (fun z:SpaceModel=>H.cut.inclusion (e.symm z)) (e x):=H.cut.embedding.continuous.continuousAt.comp hdI.continuousAt
  have atp:H.cut.inclusion (e.symm (e x))∈d.source:=hs ▸ hp
  refine ⟨congrArg d hs.symm,cc,?_,?_,?_⟩
  · intro v hv
    rw [hJ.fderiv,chartB_read_at_source H.g p p hp]
    have hid (u:TVec p):chartBackward p p u=u:=by
      have h:=chartBackward_forward p p hp u
      change chartBackward p p (mfderiv STModel STModel d p u)=u at h
      rw [mfderiv_extChartAt_self (I:=STModel) (x:=p)] at h
      exact h
    exact lt_of_lt_of_eq (H.cut.spacelike x v hv) (congrArg₂ (fun a b:TVec p=>H.g p a b) (hid (J v)).symm (hid (J v)).symm)
  · filter_upwards [cCut.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds atp)] with y hy
    exact ⟨e.symm y,(d.left_inv hy).symm⟩
  · intro U hU
    obtain ⟨A,hAs,hAo,hxA⟩:=mem_nhds_iff.mp (inter_mem (ch.preimage_mem_nhds hU) ((isOpen_extChartAt_source x).mem_nhds hx))
    obtain ⟨V,hVo,hEq⟩:=H.cut.embedding.isInducing.isOpen_iff.mp hAo
    have hpV:p∈V:=by change x∈H.cut.inclusion ⁻¹' V;rw [hEq];exact hxA
    have pV:d.symm (d p)∈V:=by rw [d.left_inv hp];exact hpV
    filter_upwards [di.preimage_mem_nhds (hVo.mem_nhds pV),(isOpen_extChartAt_target p).mem_nhds (d.map_source hp)] with z hz hz'
    rintro ⟨y,hy⟩
    have hyA:y∈A:=by rw [←hEq];change H.cut.inclusion y∈V;rw [hy];exact hz
    obtain ⟨hyU,hS⟩:=hAs hyA
    refine ⟨e y,hyU,?_⟩
    change d (H.cut.inclusion (e.symm (e y)))=z
    rw [e.left_inv hS,hy,d.right_inv hz']
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_spacelike_cut_owns_its_same_regular_written_chart_and_the_exact_local_range_in_every_source_neighborhood
