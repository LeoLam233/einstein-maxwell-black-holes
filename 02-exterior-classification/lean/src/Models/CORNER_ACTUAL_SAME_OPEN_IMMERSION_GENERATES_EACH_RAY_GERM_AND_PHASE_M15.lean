import TOD2_CORNER_ACTUAL_ONE_POSITIVE_RAY_THROUGH_CHANGING_ORIGINAL_PHYSICAL_ROOMS_M14
import TOD2_CORNER_ACTUAL_POSITIVE_ONLY_IMMERSION_FROM_TRUE_LOCAL_METRIC_M1
import GEODESIC_ACTUAL_NORMAL_STATION

/-! Produce the chart for a selected actual point of the transverse ray
directly from the genuine physical immersion. Neither its ambient chart
nor surjectivity of its four-coordinate Jacobian is an input. -/
namespace EMClassification.WedgeEdge
open Set Filter Function GeodesicPath ClassificationInput Topology
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem gnc_actual_transverse_local_immersion_builds_its_own_room_and_actual_phase
    (H:ClassificationInput (M:=M) (S:=S)) (G:Cov2) (O Q:Set E)
    (op:IsOpen O) (qo:IsOpen Q) (inc:Q⊆O)
    (i:E→M) (si:ContMDiffOn STModel STModel ∞ i O)
    (g:∀x∈O,MetricConnectionAt G x) (reg:RegularWrittenMetric G O)
    (pair:∀z∈Q,∀u v:E,H.g (i z) (mfderiv STModel STModel i z u) (mfderiv STModel STModel i z v)=chartB G z u v)
    (x:E) (xO:x∈O) (xQ:x∈closure Q) :
    ∃ V:Set E,∃ B:ActualCompletedTransverseRoom H G V,x∈V∧ x∈closure B.positive∧
      ∀ w:GeodesicState,w.1∈V→B.launch w=(i w.1,mfderiv STModel STModel i w.1 w.2) := by
  let p:=i x
  let c:=extChartAt STModel p
  let V:=interior (O∩i ⁻¹' c.source)
  have sub:V⊆O∩i ⁻¹' c.source:=interior_subset
  have vis:x∈V:=by
    apply mem_interior_iff_mem_nhds.mpr
    refine inter_mem (op.mem_nhds xO) ?_
    have ct:ContinuousAt i x:=(si.contMDiffAt (op.mem_nhds xO)).continuousAt
    exact ct ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source (I:=STModel) p))
  let f:E→E:=c∘i
  have is (z:E) (Z:z∈V):ContMDiffAt STModel STModel ∞ i z:=si.contMDiffAt (op.mem_nhds (sub Z).1)
  have cs (z:E) (Z:z∈V):ContMDiffAt STModel STModel ∞ c (i z):=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using (show i z ∈ (extChartAt STModel p).source from (sub Z).2))
  have sm:ContDiffOn ℝ ∞ f V:=fun z Z=>(contMDiffAt_iff_contDiffAt.mp ((cs z Z).comp z (is z Z))).contDiffWithinAt
  have jac (z:E) (Z:z∈V) (v:E):fderiv ℝ f z v=chartForward p (i z) (mfderiv STModel STModel i z v):=by
    have e:mfderiv STModel STModel f z=fderiv ℝ f z:=mfderiv_eq_fderiv
    exact (congrArg (fun t:E→L[ℝ]E=>t v) e.symm).trans
      (mfderiv_comp_apply z ((cs z Z).mdifferentiableAt (by simp)) ((is z Z).mdifferentiableAt (by simp)) v)
  have eq (z:E) (Z:z∈V∩Q) (v w:E):immersionMetric (coordTensor H.g p) f z v w=chartB G z v w:=by
    change chartB (coordTensor H.g p) (c (i z)) (fderiv ℝ f z v) (fderiv ℝ f z w)=_
    rw [jac z Z.1 v,jac z Z.1 w]
    exact (H.chartPair p (sub Z.1).2 _ _).trans (pair z Z.2 v w)
  have onto (z:E) (Z:z∈V∩Q):Surjective (fderiv ℝ f z):=by
    let D:=fderiv ℝ f z
    have inj:Injective D.toLinearMap:=by
      intro v w h
      apply gnc_actual_nondegenerate_written_metric_detects_same_right_vector G z (reg z (inc Z.2)).2.1
      intro u
      rw [←eq z Z u v,←eq z Z u w]
      exact congrArg (fun a:E=>chartB (coordTensor H.g p) (f z) (D u) a) (show D v=D w from h)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) rfl).mp inj
  let B : ActualCompletedTransverseRoom H G V := {
    p := p
    f := f
    positive := V ∩ Q
    openO := isOpen_interior
    posOpen := isOpen_interior.inter qo
    posSub := inter_subset_left
    smooth := sm
    intoSource := fun _ h => c.map_source (sub h).2
    lc := fun z h => g z (sub h).1
    reg := fun z h => reg z (sub h).1
    onto := onto
    exactPull := eq }
  have hit:x∈closure (V∩Q):=by
    rw [mem_closure_iff]
    intro T t h
    obtain ⟨z,hz,k⟩:=mem_closure_iff.mp xQ (T∩V) (t.inter isOpen_interior) ⟨h,vis⟩
    exact ⟨z,hz.1,hz.2,k⟩
  refine ⟨V,B,vis,hit,?_⟩
  intro w W
  let v:M×E:=(i w.1,mfderiv STModel STModel i w.1 w.2)
  have h:stateMap f w=phaseIn p v:=Prod.ext rfl (jac w.1 W w.2)
  exact (congrArg (phaseOut p) h).trans (phaseOut_in p (sub W).2)
end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_transverse_local_immersion_builds_its_own_room_and_actual_phase
