import TOD4_TOD5_S1_ACTUAL_SAME_SOURCE_OVERLAP_FORCES_AGREEMENT_OF_TRUE_LOCAL_PROJECTION_INVERSES
import TOD4_TOD5_S1_ACTUAL_SMOOTH_TEMPORAL_HALF_MARGIN_PRODUCES_A_TRUE_POSITIVE_UNIT_VERTICAL_FIELD_R2
import TOD4_S1_ACTUAL_ROUGH_CURVE_TRUE_AUXILIARY_SPEED_RECHART

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2100000 in
/-- On the same separated source overlap, the derivative of the
one temporal scalar in the original observer direction is
unchanged under true native rechart. Hence normalizing by it
produces the same physical vertical vector in both inverse rooms.
Equality of two ambient projections without the same source
point is deliberately insufficient. -/
theorem ClassificationInput.actualS1_same_source_temporal_normalization_is_one_original_physical_vertical
    (H : ClassificationInput (M:=M) (S:=S))
    (π : X→M) (τ : X→ℝ) (V : (y : M)→TVec y)
    (A B : OpenPartialHomeomorph X M) (x : X)
    (X : x∈A.source∩B.source) (Aπ : EqOn π A A.source) (Bπ : EqOn π B B.source)
    (p q : M) (P : π x∈(extChartAt STModel p).source) (Q : π x∈(extChartAt STModel q).source) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    let a := τ∘A.symm∘e.symm
    let b := τ∘B.symm∘f.symm
    let z := e (π x)
    let w := f (π x)
    let u := chartForward p (π x) (V (π x))
    let v := chartForward q (π x) (V (π x))
    DifferentiableAt ℝ b w →
    (fderiv ℝ a z) u=(fderiv ℝ b w) v ∧
    (fderiv ℝ (H.rechart p q) z) (((fderiv ℝ a z) u)⁻¹•u)=((fderiv ℝ b w) v)⁻¹•v := by
  intro e f a b z w u v bD
  let r := H.rechart p q
  have E : r z=w := H.rechart_val P q
  have Z : z∈e.target := e.map_source P
  have rD : DifferentiableAt ℝ r z := by
    apply (H.actual_rechart_smooth_on_original_overlap p q Z ?_).differentiableAt (by simp)
    rwa [e.left_inv P]
  have eC := (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds Z)
  have E' : e.symm z=π x := e.left_inv P
  have same := actualS1_same_source_scalar_has_compatible_original_local_inverse_reads π A B x τ X Aπ Bπ
  have branch : ∀ᶠ y in 𝓝 z,(τ∘A.symm) (e.symm y)=(τ∘B.symm) (e.symm y) := by
    exact eC.tendsto.eventually (by rw [E']; exact same)
  have QS : ∀ᶠ y in 𝓝 z,e.symm y∈f.source := by
    apply eC.tendsto.eventually
    rw [E']
    exact (isOpen_extChartAt_source q).eventually_mem Q
  have R : a=ᶠ[𝓝 z] b∘r := by
    filter_upwards [branch,QS,(isOpen_extChartAt_target p).eventually_mem Z] with y J FY EY
    have E'' : r y=f (e.symm y) := by
      have L := H.rechart_val (e.map_target EY) q
      change r (e (e.symm y))=f (e.symm y) at L
      rwa [e.right_inv EY] at L
    change τ (A.symm (e.symm y))=τ (B.symm (f.symm (r y)))
    rw [E'',f.left_inv FY]
    exact J
  have b' : HasFDerivAt b (fderiv ℝ b w) (r z) := by rw [E]; exact bD.hasFDerivAt
  have D := ((b'.comp z rD.hasFDerivAt).congr_of_eventuallyEq R).fderiv
  have U : (fderiv ℝ r z) u=v := H.rechart_deriv P Q (V (π x))
  have d : (fderiv ℝ a z) u=(fderiv ℝ b w) v := by
    rw [D]
    change fderiv ℝ b w (fderiv ℝ r z u)=fderiv ℝ b w v
    rw [U]
  refine ⟨d,?_⟩
  change (fderiv ℝ r z) (((fderiv ℝ a z) u)⁻¹•u)=_ 
  rw [map_smul,d,U]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_source_temporal_normalization_is_one_original_physical_vertical
