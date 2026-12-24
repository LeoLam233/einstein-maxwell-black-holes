import TOD6_HORIZON_ACTUAL_CORNER_COMMON_PHYSICAL_KERNEL_FDERIV_RANGE
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_TG_GERM_R3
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

theorem the_same_two_actual_corner_conormal_equations_force_the_physical_vector_to_equal_the_lip_immersion_differential_of_its_own_explicit_angular_row
    {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L:(ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel) (T:(Y×ℝ)≃L[ℝ]SpaceModel) (z:SpaceTimeModel)
    (a t:Y→ℝ) (y:Y) (ha:DifferentiableAt ℝ a y) (ht:DifferentiableAt ℝ t y)
    (P Q:SpaceModel→L[ℝ]ℝ) (hP:∀u,P (T (u,fderiv ℝ a y u))=fderiv ℝ t y u)
    (hQ:∀u,Q (T (u,fderiv ℝ a y u))=fderiv ℝ t y u) (gap:P (T (0,1))≠Q (T (0,1)))
    (w:SpaceTimeModel) (wp:originalCornerAmbientConormal L P w=0) (wq:originalCornerAmbientConormal L Q w=0):
    fderiv ℝ (fun v=>z+L (t v,T (v,a v))) y (T.symm (L.symm w).2).1=w:=by
  obtain ⟨v,hv⟩:=original_corner_ambient_kernel_common_actual_fderiv_range L T z a t y ha ht P Q hP hQ gap w wp wq
  have written:=original_corner_written_lip_chain_reads_actual_tangent L T z a t y v ha ht
  have eq:(T.symm (L.symm w).2).1=v:=by rw [←hv,written,L.symm_apply_apply,T.symm_apply_apply]
  rw [eq]
  exact hv
end
end EMClassification
#print axioms EMClassification.the_same_two_actual_corner_conormal_equations_force_the_physical_vector_to_equal_the_lip_immersion_differential_of_its_own_explicit_angular_row
