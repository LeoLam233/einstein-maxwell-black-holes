import C30RSeatSpin.OriginalPhysicalTheTrueSmoothProductOfOnePhysicalEndPaysItsExactFixedCutImmersionWithoutAnIndependentRankAssumptionR3
import C30RSeatSpin.OriginalPhysicalTheIdenticalOldCutLevelUsesItsTrueSmoothAngleParametrizationWithoutDifferentiatingItsOldMarkingR2

/-! A physical end is allowed to use the actual balanced coordinate
rather than the older topological phase at its own fixed cut. The
two charts must give the same set of original physical events at
that level. Rank comes from the true smooth product, and the local
Spin data return continuously to the original counted marking. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)
local notation "ProdAngle" => ModelWithCorners.prod (𝓘(ℝ,ℝ)) Jℝ

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [T2Space X] [ChartedSpace SpaceModel X] [IsManifold CutModel ∞ X]
variable [CompactSpace Y] [SimplyConnectedSpace Y]
variable [T2Space Z] [CompactSpace Z] [ChartedSpace Ang Z] [IsManifold Jℝ ∞ Z]

theorem an_original_counted_cut_and_its_own_smooth_material_reparametrization_of_the_identical_level_produce_the_actual_local_boundary_spin_for_the_old_marking
    (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A)
    (fw : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source)
    (bw : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (f : C(Y,X)) (fi : Injective f) (sphere : Y≃ₜ actualTopologicalAngularStandardSphere) (origin : Y)
    (e : OpenPartialHomeomorph X (ℝ×Z)) (r : ℝ) (inside : ∀y,(r,y)∈e.target)
    (ef : ContMDiffOn CutModel ProdAngle ∞ e e.source)
    (eb : ContMDiffOn ProdAngle CutModel ∞ e.symm e.target)
    (same : range f=range (fun z : Z=>e.symm (r,z)))
    (unit : ∀p z,z∈(A.chart p).target → o.sign p z*o.sign p z=1)
    (sym : ∀p z,z∈(A.chart p).target→∀ a b,A.metric p z a b=A.metric p z b a)
    (pos : ∀p z,z∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v) :
    Nonempty (ActualOriginalLocalBoundarySpinFrames A o f Y) := by
  let g := actualSmoothEndFixedCutAngle e r inside
  obtain ⟨h,equal⟩ :=
    two_actual_continuous_injective_writers_of_the_identical_compact_cut_level_are_matched_by_its_own_event_preserving_homeomorphism
      f g fi (the_actual_true_fixed_level_of_a_product_collar_is_injectively_parameterized_by_its_own_angle e r inside) same
  letI : SimplyConnectedSpace Z := h.symm.toHomotopyEquiv.simplyConnectedSpace
  letI : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace Ang Z
  obtain ⟨write,rank⟩ :=
    the_same_actual_end_product_with_its_real_smooth_inverse_pays_the_old_physical_writer_and_full_two_column_rank_on_its_fixed_level
      A fw bw e r inside ef eb
  obtain ⟨L⟩ :=
    the_same_genuine_boundary_immersion_of_the_actual_angular_sphere_pulls_back_the_original_metric_and_produces_its_local_boundary_spin
      A o g write rank unit sym pos (h.symm.trans sphere) (h origin)
  exact the_actual_continuous_spin_of_a_genuine_smooth_cut_angle_returns_to_the_same_old_marking_at_each_identical_event f g h equal L

#print axioms an_original_counted_cut_and_its_own_smooth_material_reparametrization_of_the_identical_level_produce_the_actual_local_boundary_spin_for_the_old_marking
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
