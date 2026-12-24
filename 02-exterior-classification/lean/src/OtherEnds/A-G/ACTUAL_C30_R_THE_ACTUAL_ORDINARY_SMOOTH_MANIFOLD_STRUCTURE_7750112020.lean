import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
import Mathlib.Geometry.Manifold.IsManifold.Basic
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

theorem the_native_unmodified_two_real_angle_readers_of_the_true_ordinary_finite_edge_component_give_a_manifold_structure_from_their_true_overlap_germs
    {X I:Type*} [TopologicalSpace X] (A:I→OpenPartialHomeomorph X ((ℝ×ℝ)))
    (cover:∀x:X,∃i,x∈(A i).source)
    (smooth:∀i j z,z∈((A i).symm.trans (A j)).source→∃F:(ℝ×ℝ)→(ℝ×ℝ),
      (fun u=>(A j) ((A i).symm u))=ᶠ[𝓝 z]F ∧ ContDiffAt ℝ ∞ F z):
    ∃B:ChartedSpace ((ℝ×ℝ)) X,let _ : ChartedSpace ((ℝ×ℝ)) X:=B
      IsManifold 𝓘(ℝ,(ℝ×ℝ)) ∞ X ∧ atlas ((ℝ×ℝ)) X=range A ∧
       ∀x:X,x∈(chartAt ((ℝ×ℝ)) x).source ∧ ∃i,chartAt ((ℝ×ℝ)) x=A i:=by
  classical
  let V:=(ℝ×ℝ)
  let k:=fun x:X=>Classical.choose (cover x)
  have own(x:X):x∈(A (k x)).source:=Classical.choose_spec (cover x)
  let B:ChartedSpace V X:={atlas:=range A,chartAt:=fun x=>A (k x),mem_chart_source:=own,chart_mem_atlas:=fun x=>⟨k x,rfl⟩}
  refine ⟨B,?_⟩
  let _ : ChartedSpace V X:=B
  have aa:atlas V X=range A:=rfl
  have mf:IsManifold 𝓘(ℝ,V) ∞ X:=by
    apply isManifold_of_contDiffOn 𝓘(ℝ,V) ∞ X
    intro a b ia ib
    rw [aa] at ia ib
    obtain ⟨i,rfl⟩:=ia
    obtain ⟨j,rfl⟩:=ib
    intro u hu
    have marked:u∈((A i).symm.trans (A j)).source:=hu.1
    obtain ⟨F,eq,sc⟩:=smooth i j u marked
    have cmp:ContDiffAt ℝ ∞ (fun v=>(A j) ((A i).symm v)) u:=sc.congr_of_eventuallyEq eq
    exact cmp.contDiffWithinAt
  exact ⟨mf,aa,fun x=>⟨own x,k x,rfl⟩⟩
end
end EMClassification
#print axioms EMClassification.the_native_unmodified_two_real_angle_readers_of_the_true_ordinary_finite_edge_component_give_a_manifold_structure_from_their_true_overlap_germs
