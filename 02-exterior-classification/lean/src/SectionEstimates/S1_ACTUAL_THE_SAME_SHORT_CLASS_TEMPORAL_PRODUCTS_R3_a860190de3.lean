import TOD4_TOD5_S1_ACTUAL_THE_LARGER_TRUE_TEMPORAL_PRODUCT_READS_THE_SAME_COMPACT_LABELLED_VERTICAL_ON_ITS_ENTIRE_SHORT_CLOCK
import TOD4_TOD5_S1_ACTUAL_THE_INTRINSIC_VISIBLE_BASE_READS_ONLY_TRUE_RETURNS_IN_A_LARGER_SELECTED_VERTICAL_WINDOW
import TOD4_TOD5_S1_ACTUAL_TWO_LARGER_REAL_TEMPORAL_WINDOWS_AGREE_ON_THEIR_TRUE_WEAK_HEIGHT_ON_THE_INTERIOR_VISIBLE_BASE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2400000 in
/-- Equality of the two short quotient classes restarts the
actual larger temporal products at their common original
source label. The full overlap follows by the one genuine
normalized ODE there, even if the two curves leave the
smaller quotient source before returning. -/
theorem ClassificationInput.actualS1_same_short_class_forces_full_labelled_overlap_of_the_two_larger_original_temporal_products
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (y : M)→TVec y)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (D : ActualS1ShortLocalFlowData U φ r)
    (clk : ∀ x∈U,∀ s∈Icc (-r) r,τ (φ (s,x))=τ x+s)
    (A B : ActualS1PhysicalTemporalNativeRoom π τ V)
    (f g : ℝ→X) (a b : ℝ)
    (aU : f a∈U) (bU : g b∈U) (fa : τ (f a)=a) (gb : τ (g b)=b)
    (move : ∀ t∈Ioo (-r) r,φ (t,f a)=f (a+t))
    (fC : ContinuousOn f (Ioo (a-r) (a+r))) (gC : ContinuousOn g (Ioo (b-r) (b+r)))
    (fD : ∀ t∈Ioo (a-r) (a+r),A.readsArc f t)
    (gD : ∀ t∈Ioo (b-r) (b+r),B.readsArc g t) :
    let R := actualS1ShortLocalFlowSetoid U φ r D
    Quotient.mk R ⟨f a,aU⟩=Quotient.mk R ⟨g b,bU⟩ →
      EqOn f g (Ioo (a-r) (a+r)∩Ioo (b-r) (b+r)) := by
  intro R Q
  obtain ⟨s,S',E⟩ : ∃ s∈Icc (-r) r,φ (s,f a)=g b := Quotient.exact Q
  have R' : s∈Icc (-(2*r)) (2*r) := ⟨by linarith only [D.positive,S'.1],by linarith only [D.positive,S'.2]⟩
  have L : s∈Ioo (-r) r := abs_lt.mp (D.nonreturn _ aU _ bU _ R' E)
  have K := clk _ aU s S'
  rw [E,fa,gb] at K
  have J : f b=g b := calc
    f b=f (a+s) := congrArg f K
    _=φ (s,f a) := (move s L).symm
    _=g b := E
  let I := Ioo (a-r) (a+r)∩Ioo (b-r) (b+r)
  have Io : IsOpen I := isOpen_Ioo.inter isOpen_Ioo
  have Ic : IsPreconnected I := ((convex_Ioo _ _).inter (convex_Ioo _ _)).isPreconnected
  have bI : b∈I := ⟨⟨by linarith only [K,L.1],by linarith only [K,L.2]⟩,
    ⟨by linarith only [D.positive],by linarith only [D.positive]⟩⟩
  refine actualS1_true_vertical_arcs_on_separated_source_are_unique_from_same_projection_inverse_ode_germ
    I Io Ic f g (fC.mono inter_subset_left) (gC.mono inter_subset_right) ?_ b bI J
  intro t T E'
  obtain ⟨q,Z,Q',ZS,P,U'⟩ :=
    H.actualS1_two_original_native_vertical_arcs_read_one_ode_germ_at_same_source π πC τ V A B
      (Ioo (a-r) (a+r)) (Ioo (b-r) (b+r)) isOpen_Ioo isOpen_Ioo f g gC fD gD t t T.1 T.2 E'
  refine ⟨q,Z,Q',ZS,?_⟩
  filter_upwards [P,U'] with u P U
  exact ⟨P.1,U.1,P.2,U.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_short_class_forces_full_labelled_overlap_of_the_two_larger_original_temporal_products

