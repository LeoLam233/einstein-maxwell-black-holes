import TOD6_OTHER_END_ACTUAL_AN_ACTUAL_SMOOTH_NULL_GENERATOR_FROM_A_TRUE_NATIVE_THREE_COLUMN_SECTION_HAS_ITS_JOINT_FLOW_OF_ALL_ORDERS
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

theorem the_actual_native_null_generator_flow_translates_only_its_own_time_coordinate_on_a_whole_open_neighborhood_and_owns_its_exact_label_readback_at_full_original_smoothness
    (K:SpaceTimeModel→SpaceTimeModel) (Φ:OriginalGeneratorTubeParameters→SpaceTimeModel)
    (J:OriginalGeneratorTubeParameters≃L[ℝ]SpaceTimeModel)
    (zero:Φ 0=0) (reg:ContDiffAt ℝ ∞ Φ 0) (dΦ:HasFDerivAt Φ J.toContinuousLinearMap 0)
    (time:∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,
      HasDerivAt (fun s:ℝ=>Φ (s,q.2)) (K (Φ q)) q.1):
    ∃ R:SpaceTimeModel→OriginalGeneratorTubeParameters,
      R 0=0 ∧ ContDiffAt ℝ ∞ R 0 ∧ HasFDerivAt R J.symm.toContinuousLinearMap 0 ∧
      (∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,R (Φ q)=q) ∧
      ∀ᶠ y:SpaceTimeModel in 𝓝 0,Φ (R y)=y ∧ fderiv ℝ R y (K y)=(1,(0,0)):=by
  let I:=reg.toOpenPartialHomeomorph Φ dΦ (by decide)
  let R:=I.symm
  have src:(0:OriginalGeneratorTubeParameters)∈I.source:=reg.mem_toOpenPartialHomeomorph_source dΦ (by decide)
  have target:0∈I.target:=zero ▸ I.map_source src
  have R0:R (0:SpaceTimeModel)=0:=by rw [←zero];exact I.left_inv src
  have smooth:ContDiffAt ℝ ∞ R 0:=zero ▸ reg.to_localInverse dΦ (by decide)
  have srcN:∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,q∈I.source:=I.open_source.mem_nhds src
  have targetN:∀ᶠ y:SpaceTimeModel in 𝓝 0,y∈I.target:=I.open_target.mem_nhds target
  have left:∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,R (Φ q)=q:=srcN.mono fun y hy=>I.left_inv hy
  let b:=fderiv ℝ R 0
  have dR:HasFDerivAt R b (Φ 0):=zero.symm ▸ (smooth.differentiableAt (by decide)).hasFDerivAt
  have identity:HasFDerivAt (fun y:OriginalGeneratorTubeParameters=>y) (b.comp J.toContinuousLinearMap) 0:=
    (dR.comp 0 dΦ).congr_of_eventuallyEq (left.mono fun y h=>h.symm)
  have eq:b.comp J.toContinuousLinearMap=ContinuousLinearMap.id ℝ OriginalGeneratorTubeParameters:=
    identity.unique (hasFDerivAt_id 0)
  have bm:b=J.symm.toContinuousLinearMap:=by
    apply ContinuousLinearMap.ext
    intro y
    have h:=DFunLike.congr_fun eq (J.symm y)
    change b (J (J.symm y))=J.symm y at h
    rwa [J.apply_symm_apply] at h
  have first:HasFDerivAt R J.symm.toContinuousLinearMap 0:=by rw [←bm];exact zero ▸ dR
  have htend:Tendsto R (𝓝 0) (𝓝 0):=R0 ▸ smooth.continuousAt.tendsto
  have dnear:∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ (1+1) R y:=(show ContDiffAt ℝ (1+1) R 0 from smooth.of_le (by simp)).eventually (by decide)
  refine ⟨R,R0,smooth,first,left,?_⟩
  filter_upwards [targetN,htend.eventually time,dnear] with y hy jt jr
  let q:=R y
  have right:Φ q=y:=I.right_inv hy
  have nearSource:q∈I.source:=I.map_target hy
  let line:=fun s:ℝ=>(s,q.2)
  have c:ContinuousAt line q.1:=continuousAt_id.prodMk continuousAt_const
  have atLine:line q.1=q:=rfl
  have germ:(fun s:ℝ=>R (Φ (line s)))=ᶠ[𝓝 q.1] line:=
    (c.eventually (atLine.symm ▸ I.open_source.mem_nhds nearSource)).mono fun s hs=>I.left_inv hs
  have jr':HasFDerivAt R (fderiv ℝ R y) (Φ q):=right.symm ▸ (jr.differentiableAt (by decide)).hasFDerivAt
  have dLine:HasDerivAt line (1,(0,0)) q.1:=(hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have j:=(jr'.comp_hasDerivAt q.1 jt).unique (dLine.congr_of_eventuallyEq germ)
  have jj:fderiv ℝ R y (K (Φ q))=(1,(0,0)):=j
  rw [right] at jj
  exact ⟨right,jj⟩
end
end EMClassification
#print axioms EMClassification.the_actual_native_null_generator_flow_translates_only_its_own_time_coordinate_on_a_whole_open_neighborhood_and_owns_its_exact_label_readback_at_full_original_smoothness
