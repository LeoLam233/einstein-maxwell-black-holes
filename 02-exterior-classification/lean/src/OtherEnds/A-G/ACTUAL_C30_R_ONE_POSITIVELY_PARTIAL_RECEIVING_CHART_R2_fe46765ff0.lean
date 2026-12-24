import TOD6_OTHER_END_ACTUAL_C30R_THE_SINGLE_TRUE_FAR_BRANCH_GIVES_DEGREE_ONE_FOR_EVERY_COMPACT_TEST_INSIDE_ITS_OWN_PARTIAL_QUOTIENT_CHART_WITHOUT_EXTENDING_THAT_CHART_OUTSIDE_THE_REMOTE_REGION_R2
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

open Tod3.SpinClifford Tod3.RestHarmonic Tod4

/-- Properness by itself does not make a remote germ single-sheeted. Here the
single sheet comes from the whole actual preimage having its given inverse.
A positive Jacobian at one point then prices every test in a full receiving
window, without assuming rank away from the distant branch. -/
theorem originalSection_a_single_calibrated_point_of_the_whole_genuine_remote_branch_produces_a_positive_test_window_with_no_additional_sheet
    {X Q:Type*}[TopologicalSpace X][TopologicalSpace Q]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(V:Set Q)(vo:IsOpen V)(T:(π ⁻¹' V)≃ₜV)
    (proj:∀w:(π ⁻¹' V),(T w).val=π w.val)
    (p:X)(pv:π p∈V)(e:OpenPartialHomeomorph Q SpaceModel)(pe:π p∈e.source)
    (source:p∈(A.chart p).source)
    (smooth:ContDiffAt ℝ ∞ (actualOriginalProjectionWriting A (e∘π) p) (A.chart p p))
    (positive:0<(actualSpatialJacobian (actualOriginalProjectionWriting A (e∘π) p) (A.chart p p)).det):
    ∃U:Set SpaceModel,IsOpen U∧e (π p)∈U∧U⊆e.target∧
      let N:=π ⁻¹' (e.source∩e ⁻¹' U)
      N⊆(A.chart p).source ∧ InjOn (e∘π) N∧U⊆(e∘π) '' N ∧
      ∀z∈(A.chart p) '' N,0<(actualSpatialJacobian (actualOriginalProjectionWriting A (e∘π) p) z).det:=by
  classical
  let c:=A.chart p
  let f:=actualOriginalProjectionWriting A (e∘π) p
  let x:=c p
  have fd:ContinuousAt (fderiv ℝ f) x:=(smooth.fderiv_right (m:=0) (by simp)).continuousAt
  have mat:ContinuousAt (actualSpatialJacobian f) x:=by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro k
    simp only [actualSpatialJacobian,actual_spatial_transfer_axis]
    exact ((PiLp.proj 2 (fun _:Ix3=>ℝ) i:SpaceModel→L[ℝ]ℝ).continuous.continuousAt).comp (fd.clm_apply continuousAt_const)
  have det:ContinuousAt (fun y=>(actualSpatialJacobian f y).det) x:=
    (show Continuous (fun M:SpinRealMatrix=>M.det) from continuous_id.matrix_det).continuousAt.comp mat
  have P:∀ᶠ y in 𝓝 x,0<(actualSpatialJacobian f y).det:=
    det.tendsto.eventually (Ioi_mem_nhds positive)
  obtain ⟨B,bp,bo,xb⟩:=_root_.mem_nhds_iff.mp P
  let W:=c.source∩c ⁻¹' B
  have wo:IsOpen W:=c.continuousOn.isOpen_inter_preimage c.open_source bo
  have wp:p∈W:=⟨source,xb⟩
  let back:V→X:=fun q=>(T.symm q).val
  have cb:Continuous back:=continuous_subtype_val.comp T.symm.continuous
  have undo(w:(π ⁻¹' V)):back (T w)=w.val:=congrArg Subtype.val (T.symm_apply_apply w)
  have pin:T (⟨p,pv⟩:(π ⁻¹' V))=⟨π p,pv⟩:=Subtype.ext (proj _)
  let U₀:Set Q:=Subtype.val '' (back ⁻¹' W)
  have uo:IsOpen U₀:=vo.isOpenMap_subtype_val _ (wo.preimage cb)
  have low:π p∈U₀:=by
    refine ⟨⟨π p,pv⟩,?_,rfl⟩
    change back ⟨π p,pv⟩∈W
    rw [←pin,undo]
    exact wp
  let U:=e.target∩e.symm ⁻¹' U₀
  have out:IsOpen U:=e.symm.continuousOn.isOpen_inter_preimage e.open_target uo
  have start:e (π p)∈U:=⟨e.map_source pe,by change e.symm (e (π p))∈U₀; rwa [e.left_inv pe]⟩
  let N:=π ⁻¹' (e.source∩e ⁻¹' U)
  have small(z:X)(hz:z∈N):π z∈V∧z∈W:=by
    obtain ⟨q,hq,eq⟩:=hz.2.2
    have qeq:q.val=π z:=eq.trans (e.left_inv hz.1)
    have zv:π z∈V:=qeq ▸ q.property
    have te:T (⟨z,zv⟩:π ⁻¹' V)=q:=Subtype.ext ((proj _).trans qeq.symm)
    refine ⟨zv,?_⟩
    change back q∈W at hq
    rw [←te,undo] at hq
    exact hq
  refine ⟨U,out,start,inter_subset_left,fun z h=>(small z h).2.1,?_,?_,?_⟩
  · intro z hz w hw eq
    have same:π z=π w:=e.injOn hz.1 hw.1 eq
    let v:π ⁻¹' V:=⟨z,(small z hz).1⟩
    let a:π ⁻¹' V:=⟨w,(small w hw).1⟩
    have st:T v=T a:=Subtype.ext ((proj v).trans (same.trans (proj a).symm))
    exact congrArg Subtype.val (T.injective st)
  · intro y hy
    obtain ⟨q,_,eq⟩:=hy.2
    let z:π ⁻¹' V:=T.symm q
    have qz:π z.val=q.val:=(proj z).symm.trans (congrArg Subtype.val (T.apply_symm_apply q))
    have ey:π z.val=e.symm y:=qz.trans eq
    have ev:e (π z.val)=y:=by rw [ey,e.right_inv hy.1]
    refine ⟨z.val,⟨?_,?_⟩,ev⟩
    · rw [ey];exact e.map_target hy.1
    · change e (π z.val)∈U
      rwa [ev]
  · rintro _ ⟨z,hz,rfl⟩
    exact bp (small z hz).2.2
end
end EMClassification
#print axioms EMClassification.originalSection_a_single_calibrated_point_of_the_whole_genuine_remote_branch_produces_a_positive_test_window_with_no_additional_sheet
