import TOD4_TOD5_S1_ACTUAL_THE_RESTRICTED_MANIFOLD_CHART_READS_THE_SAME_AMBIENT_DONOR_AND_WEIGHT_WITH_THEIR_TRUE_JETS
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 5200000 in
/-- A true smooth donor composes with the actual native
writer on its active support. No global comparison of the
chosen manifold chart with an arbitrary chart is required. -/
theorem actualS1_one_true_donor_on_the_restricted_native_writer_is_smooth_at_every_actual_active_point
    {Q : Type*} [TopologicalSpace Q] (A : Set Q)
    [ChartedSpace SpaceModel A] [IsManifold CutModel ∞ A]
    (e : OpenPartialHomeomorph Q SpaceModel) (f : OpenPartialHomeomorph A SpaceModel)
    (H : f∈atlas SpaceModel A) (eq : ∀ z : A,f z=e z.val)
    (u : SpaceModel→ℝ) (x : A) (X : x∈f.source) (s : ContDiffAt ℝ ∞ u (e x.val)) :
    ContMDiffAt CutModel RModel ∞ (fun z : A=>u (e z.val)) x := by
  have S : ContMDiffAt CutModel RModel ∞ u (f x) :=
    contMDiffAt_iff_contDiffAt.mpr (eq x ▸ s)
  have Z : ContMDiffAt CutModel CutModel ∞ f x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) H) X
  have h : (u∘f)=(fun z : A=>u (e z.val)) := funext (fun z=>congrArg u (eq z))
  exact h ▸ S.comp x Z

set_option maxHeartbeats 6800000 in
/-- Write the actual finite partition in one of its own
restricted receiving charts. The compact derivative price is
then paid by the true manifold weight itself, rather than
by postulating a separate smooth Euclidean extension. -/
theorem actualS1_one_true_restricted_receiving_atlas_chart_pays_a_compact_full_derivative_for_its_actual_partition
    {Y I : Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (f : OpenPartialHomeomorph Y SpaceModel) (H : f∈atlas SpaceModel Y)
    (N : Set Y) (NO : IsOpen N) (K : Set SpaceModel) (KC : IsCompact K) (KT : K⊆f.target)
    (KN : MapsTo f.symm K N) (S : Finset I) (χ : I→Y→ℝ)
    (smooth : ∀ i∈S,ContMDiffOn CutModel RModel ∞ (χ i) N) :
    (∀ x∈K,∀ i∈S,DifferentiableAt ℝ (χ i∘f.symm) x) ∧
      ∃ L≥0,∀ x∈K,∀ v : SpaceModel,
        (∑ i∈S,|fderiv ℝ (χ i∘f.symm) x v|)≤L*‖v‖ := by
  let O := f.target∩f.symm ⁻¹' N
  have OO : IsOpen O := f.continuousOn_symm.isOpen_inter_preimage f.open_target NO
  have KO : K⊆O := fun x X=>⟨KT X,KN X⟩
  have fS : ContMDiffOn CutModel CutModel ∞ f.symm f.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) H)
  have sm (i : I) (J : i∈S) : ContDiffOn ℝ ∞ (χ i∘f.symm) O :=
    contMDiffOn_iff_contDiffOn.mp ((smooth i J).comp (fS.mono inter_subset_left) (fun _ Z=>Z.2))
  exact ⟨fun x X i J=>((sm i J).contDiffAt (OO.mem_nhds (KO X))).differentiableAt (by simp),
    actualS1_one_compact_native_region_pays_a_single_derivative_price_for_all_partition_weights
      S (fun i=>χ i∘f.symm) K O KC OO KO sm⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_true_donor_on_the_restricted_native_writer_is_smooth_at_every_actual_active_point
#print axioms EMClassification.Tod4.actualS1_one_true_restricted_receiving_atlas_chart_pays_a_compact_full_derivative_for_its_actual_partition
