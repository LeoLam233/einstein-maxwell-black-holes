import TOD4_TOD5_S1_ACTUAL_TWO_TRUE_ORIGINAL_VERTICAL_ARCS_HAVE_THE_SAME_NORMALIZED_ODE_GERM_WHEN_THEIR_LABELS_MEET_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A genuine local product with the original normalized time
column is not a different vertical motion. As long as its local
chart actually exists, its source-valued orbit and the compact
short vertical orbit agree on their exact common elapsed clock.
No projected equality of two distinct labels is used. -/
theorem ClassificationInput.actualS1_larger_genuine_original_product_uses_the_same_source_orbit_on_the_entire_short_clock
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (y : M)→TVec y) (U : Set X) (r : ℝ) (r₀ : 0<r)
    (Φ : X×ℝ→X) (C : ContinuousOn Φ (U×ˢIcc (-r) r))
    (x : X) (xU : x∈U) (zero : Φ (x,0)=x)
    (c : ℝ→X) (cC : ContinuousOn c (Ioo (-r) r)) (c0 : c 0=x)
    (R P : ActualS1PhysicalTemporalNativeRoom π τ V)
    (F : ∀ t∈Ioo (-r) r,R.readsArc (fun s=>Φ (x,s)) t)
    (G : ∀ t∈Ioo (-r) r,P.readsArc c t) :
    EqOn (fun s=>Φ (x,s)) c (Ioo (-r) r) := by
  let I := Ioo (-r) r
  let f : ℝ→X := fun t=>Φ (x,t)
  have Io : IsOpen I := isOpen_Ioo
  have fC : ContinuousOn f I := C.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ T=>⟨xU,Ioo_subset_Icc_self T⟩)
  refine actualS1_true_vertical_arcs_on_separated_source_are_unique_from_same_projection_inverse_ode_germ
    I Io isPreconnected_Ioo f c fC cC ?_ 0 ⟨neg_lt_zero.mpr r₀,r₀⟩ (zero.trans c0.symm)
  intro t T E
  obtain ⟨e,Z,X,ZS,L,B⟩ := H.actualS1_two_original_native_vertical_arcs_read_one_ode_germ_at_same_source
    π πC τ V R P I I Io Io f c cC F G t t T T E
  refine ⟨e,Z,X,ZS,?_⟩
  filter_upwards [L,B] with s A B
  exact ⟨A.1,B.1,A.2,B.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_larger_genuine_original_product_uses_the_same_source_orbit_on_the_entire_short_clock
