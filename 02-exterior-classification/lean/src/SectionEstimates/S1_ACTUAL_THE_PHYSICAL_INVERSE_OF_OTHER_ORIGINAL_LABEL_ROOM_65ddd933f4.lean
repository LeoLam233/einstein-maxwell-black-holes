import TOD4_TOD5_S1_ACTUAL_THE_SMOOTH_FIXED_CLOCK_READ_IS_THE_ACTUAL_SHORT_TRANSVERSE_CHART_CHANGE
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_NATIVE_PRODUCT_HAS_A_WHOLE_SMOOTH_INVERSE_ROOM_NOT_MERELY_ITS_CENTER_JET_R2

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 1600000 in
/-- The target product's true inverse in another receiving
native source room is the target's physical inverse composed
with the genuine transition of the two native physical charts.
All nearby equalities use the same lifted source label. -/
theorem actualS1_true_target_product_inverse_is_smooth_through_the_actual_other_physical_source_chart
    {X : Type*} [TopologicalSpace X]
    (N N' : OpenPartialHomeomorph X SpaceTimeModel)
    (G : OpenPartialHomeomorph (ℝ×SpaceModel) X)
    (E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
    (J : SpaceTimeModel→SpaceTimeModel) (x : X)
    (X : x∈N.source∩N'.source∩G.target)
    (JG : ∀ z∈N.source∩N'.source,J (N z)=N' z)
    (Gread : ∀ q∈G.source,q∈E.source∧E q=N' (G q))
    (JM : ContDiffAt ℝ ∞ J (N x))
    (EM : ContDiffAt ℝ ∞ E.symm (N' x)) :
    ContDiffAt ℝ ∞ (G.symm∘N.symm) (N x) := by
  have XN : x∈N.source := X.1.1
  have NG : N x∈N.target := N.map_source XN
  have Jx : J (N x)=N' x := JG x X.1
  have M : ContDiffAt ℝ ∞ (E.symm∘J) (N x) := by
    apply ContDiffAt.comp (N x) _ JM
    rwa [Jx]
  have NE : ContinuousAt N.symm (N x) := N.symm.continuousOn.continuousAt (N.open_target.mem_nhds NG)
  have W : ∀ᶠ q in 𝓝 (N x),N.symm q∈N'.source∩G.target := by
    have w : N.symm (N x)∈N'.source∩G.target := by rw [N.left_inv XN]; exact ⟨X.1.2,X.2⟩
    exact NE.tendsto.eventually ((N'.open_source.inter G.open_target).mem_nhds w)
  apply M.congr_of_eventuallyEq
  filter_upwards [W,N.open_target.eventually_mem NG] with u U T
  let z := N.symm u
  have Z : z∈N.source := N.map_target T
  let w := G.symm z
  have V : w∈G.source := G.map_target U.2
  obtain ⟨E',Er⟩ := Gread w V
  have a : E w=N' z := Er.trans (congrArg (fun z=>N' z) (G.right_inv U.2))
  have b : J u=N' z := by
    have c := JG z ⟨Z,U.1⟩
    rwa [show N z=u from N.right_inv T] at c
  change w=E.symm (J u)
  rw [b,←a,E.left_inv E']

/-- The forward chart expression of a first-clock product is
the actual native smooth physical product, on its own genuine
open source, not just at a single jet-bearing point. -/
theorem actualS1_actual_forward_native_product_is_smooth_in_its_true_receiving_chart
    {X : Type*} [TopologicalSpace X] (N : OpenPartialHomeomorph X SpaceTimeModel)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) X)
    (E : (ℝ×SpaceModel)→SpaceTimeModel) (q : ℝ×SpaceModel)
    (Q : q∈F.source) (R : ∀ z∈F.source,N (F z)=E z) (S : ContDiffAt ℝ ∞ E q) :
    ContDiffAt ℝ ∞ (N∘F) q :=
  S.congr_of_eventuallyEq ((F.open_source.eventually_mem Q).mono fun z Z=>R z Z)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_target_product_inverse_is_smooth_through_the_actual_other_physical_source_chart
#print axioms EMClassification.Tod4.actualS1_actual_forward_native_product_is_smooth_in_its_true_receiving_chart

