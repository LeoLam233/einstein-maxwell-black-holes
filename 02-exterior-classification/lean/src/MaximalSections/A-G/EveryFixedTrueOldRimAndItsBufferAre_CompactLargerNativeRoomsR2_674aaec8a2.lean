import C30RTod5EveryLiteralOriginalCompactTubeEntersBothActualNativeFillingCopiesInAllItsOwnChartsR3

namespace EMClassification.Tod4
open Set Filter Function Metric Topology
open Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {Q:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q][IsManifold CutModel ∞ Q]

set_option maxHeartbeats 0 in
/-- Choose one finite receiving atlas on the actual fixed retained
rim, before selecting a later fill. The entire larger physical
receiving buffers stay in a single original compact set. -/
theorem c30rTod5_every_fixed_old_rim_has_one_finite_original_receiving_atlas_whose_entire_larger_buffers_lie_in_one_original_compact
    (K O:Set Q)(Kc:IsCompact K)(Oo:IsOpen O)(KO:K⊆O):
    ∃(F:Finset K)(r:K→ℝ)(B:Set Q),IsCompact B ∧ K⊆B ∧ B⊆O ∧
    (∀q:K,0<r q) ∧
    (∀q∈F,
      let e:=extChartAt CutModel q.val
      closedBall (e q.val) (2*r q)⊆e.target ∧
      e.symm '' closedBall (e q.val) (2*r q)⊆B) ∧
    ∀x∈K,∃q∈F,
      let e:=extChartAt CutModel q.val
      x∈e.source ∧ e x∈ball (e q.val) (r q):=by
  classical
  let e(q:K):PartialEquiv Q SpaceModel:=extChartAt CutModel q.val
  let V(q:K):Set SpaceModel:=(e q).target∩(e q).symm ⁻¹' O
  have vo(q:K):IsOpen (V q):=(continuousOn_extChartAt_symm (I:=CutModel) q.val).isOpen_inter_preimage
    (isOpen_extChartAt_target q.val) Oo
  have qe(q:K):q.val∈(e q).source:=mem_extChartAt_source q.val
  have qv(q:K):e q q.val∈V q:=⟨(e q).map_source (qe q),by change (e q).symm (e q q.val)∈O;rw [(e q).left_inv (qe q)];exact KO q.property⟩
  have room(q:K):∃r>0,closedBall (e q q.val) (2*r)⊆V q:=by
    obtain ⟨D,Dp,DO⟩:=Metric.isOpen_iff.mp (vo q) (e q q.val) (qv q)
    refine ⟨D/4,by positivity,?_⟩
    exact (closedBall_subset_ball (show 2*(D/4)<D by linarith only [Dp])).trans DO
  choose r rp good using room
  let U(q:K):Set Q:=(e q).source∩(e q) ⁻¹' (ball (e q q.val) (r q))
  have uo(q:K):IsOpen (U q):=(continuousOn_extChartAt (I:=CutModel) q.val).isOpen_inter_preimage
     (isOpen_extChartAt_source q.val) isOpen_ball
  have cover:K⊆⋃q:K,U q:=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,⟨qe ⟨x,hx⟩,mem_ball_self (rp ⟨x,hx⟩)⟩⟩
  obtain ⟨F,cov⟩:=Kc.elim_finite_subcover U uo cover
  let T(q:K):Set Q:=(e q).symm '' closedBall (e q q.val) (2*r q)
  have tc(q:K):IsCompact (T q):=
    (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm (I:=CutModel) q.val).mono
      (fun y hy=>(good q hy).1))
  have ofT(q:K):T q⊆O:=by
    rintro x ⟨y,Y,rfl⟩
    exact (good q Y).2
  let B:=K∪⋃q∈F,T q
  refine ⟨F,r,B,Kc.union (F.finite_toSet.isCompact_biUnion (fun q _=>tc q)),subset_union_left,?_,rp,?_,?_⟩
  · exact union_subset KO (iUnion₂_subset (fun q _=>ofT q))
  · intro q hq
    exact ⟨fun y hy=>(good q hy).1,fun x hx=>Or.inr (mem_iUnion₂.mpr ⟨q,hq,hx⟩)⟩
  · intro x hx
    obtain ⟨q,hq,hh⟩:=mem_iUnion₂.mp (cov hx)
    exact ⟨q,hq,hh⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_fixed_old_rim_has_one_finite_original_receiving_atlas_whose_entire_larger_buffers_lie_in_one_original_compact
