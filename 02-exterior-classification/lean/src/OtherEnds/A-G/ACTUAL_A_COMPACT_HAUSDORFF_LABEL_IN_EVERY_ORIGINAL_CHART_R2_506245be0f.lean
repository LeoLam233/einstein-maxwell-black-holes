import TOD6_OTHER_END_ACTUAL_COMPACT_ACTUAL_LABEL_CHARTS_WITH_THEIR_TRUE_COCYCLES_PRODUCE_AN_ALL_REAL_TIME_ACTION_WITH_EXACT_LOCAL_READINGS_AND_TWO_SIDED_INVERSES_R4
import Mathlib.Topology.Separation.Regular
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

theorem a_compact_Hausdorff_original_label_surface_requires_only_its_pointwise_true_chart_actions_and_germ_cocycles_to_obtain_one_global_action_read_correctly_in_every_original_chart
    {X I:Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] (O:I→Set X)
    (op:∀i,IsOpen (O i))(cover:∀x:X,∃i,x∈O i) (F:I→ℝ×X→X)
    (zero:∀i x,x∈O i→F i (0,x)=x) (regular:∀i x,x∈O i→ContinuousAt (F i) (0,x))
    (overlap:∀i j x,x∈O i→x∈O j→∀ᶠ b in 𝓝 ((0:ℝ),x),F i b=F j b)
    (law:∀i x,x∈O i→∀ᶠ b in 𝓝 (((0:ℝ),(0:ℝ)),x),F i (b.1.1+b.1.2,b.2)=F i (b.1.1,F i (b.1.2,b.2))):
    ∃P:ℝ→X→X,(∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      (∀s x,P (-s) (P s x)=x ∧ P s (P (-s) x)=x) ∧
      ∀i x,x∈O i→(fun b:ℝ×X=>P b.1 b.2)=ᶠ[𝓝 ((0:ℝ),x)]F i:=by
  classical
  choose i own using cover
  have cores(x:X):∃C:Set X,C∈𝓝 x ∧ IsClosed C ∧ C⊆O (i x):=exists_mem_nhds_isClosed_subset ((op _).mem_nhds (own x))
  choose C Cn Cc sub using cores
  have ins:univ⊆⋃x:X,interior (C x):=fun x _=>mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (Cn x)⟩
  obtain ⟨t,tc⟩:=isCompact_univ.elim_finite_subcover (fun x:X=>interior (C x)) (fun _=>isOpen_interior) ins
  let A:Type _:=t
  let j:=fun a:A=>i (a:t).val
  let K:=fun a:A=>C (a:t).val
  have stay(a:A):K a⊆O (j a):=sub _
  have full(x:X):∃a:A,x∈K a:=by
    obtain ⟨q,qs⟩:=mem_iUnion.mp (tc (mem_univ x))
    obtain ⟨qt,qh⟩:=mem_iUnion.mp qs
    exact ⟨⟨q,qt⟩,interior_subset qh⟩
  obtain ⟨P,z,pa,inv,read⟩:=the_actual_cocyclic_local_generator_angle_flows_on_one_compact_component_generate_a_global_real_action_and_intrinsically_invertible_motion_at_each_time_with_exact_original_local_chart_germs K (fun a=>Cc (a:t).val) full (fun a=>F (j a))
    (fun a x h=>zero _ x (stay a h)) (fun a x h=>regular _ x (stay a h))
    (fun a b x ha hb=>overlap _ _ x (stay a ha) (stay b hb)) (fun a x h=>law _ x (stay a h))
  refine ⟨P,z,pa,inv,?_⟩
  intro k x xk
  obtain ⟨a,xa⟩:=full x
  exact (read a x xa).trans (overlap (j a) k x (stay a xa) xk)
end
end EMClassification
#print axioms EMClassification.a_compact_Hausdorff_original_label_surface_requires_only_its_pointwise_true_chart_actions_and_germ_cocycles_to_obtain_one_global_action_read_correctly_in_every_original_chart
