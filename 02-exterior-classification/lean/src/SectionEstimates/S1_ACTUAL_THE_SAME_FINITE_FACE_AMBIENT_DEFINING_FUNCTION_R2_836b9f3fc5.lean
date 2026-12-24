import TOD4_TOD5_S1_ACTUAL_THE_FINAL_BLEND_OWNS_ITS_ORIGINAL_DOC_CROSSING_CLOCK_THROUGH_THE_SAME_TRUE_PRODUCT_INVERSE_R4
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTHED_FINITE_FACE_OWNS_ITS_AMBIENT_DEFINING_FUNCTION_AND_POSITIVE_NULL_DIFFERENTIAL_R2
import TOD4_TOD5_S1_ACTUAL_THE_SAME_SMOOTHED_CONORMAL_MARGIN_TRANSFERS_TO_EVERY_REAL_RECEIVING_CHART_WITH_ITS_OWN_INVERSE_NORM_R4

namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 11800000 in
/-- The same finite-graph price used in the physical product
pays the ambient smooth level function right at its boundary.
The cost is only the norm of the *actual* forward derivative.
No independent positive ambient cone price or new cut-specific
future field is needed, and the base event need not be in the DOC. -/
theorem ClassificationInput.actualS1_the_true_native_cone_margin_at_its_same_finite_face_pays_the_ambient_zero_germ_and_original_null_sign
    (H : ClassificationInput (M:=M) (S:=S)) (p m : M)
    (P : p∈(extChartAt STModel m).source)
    (F : OpenPartialHomeomorph ActualS1NativeProductModel SpaceTimeModel)
    (h : SpaceModel→ℝ) :
    let e := extChartAt STModel m
    let x := e p
    let q := F.symm x
    let G := coordTensor H.g m
    let V := writtenTime H.timeDirection m
    let g := actualS1NativeProductMetric G F
    x∈F.target→q.1=h q.2→
    ContDiffAt ℝ ∞ F.symm x→ContDiffAt ℝ ∞ F q→ContDiffAt ℝ ∞ h q.2→
    ChartTimelike G V x (fderiv ℝ F q (1,0))→
    ∀ μ>0,
      (∀ v : ActualS1NativeProductModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→
        μ≤v.1-fderiv ℝ h q.2 v.2)→
      ∃ ρ : M→ℝ,ContMDiffAt STModel RModel ∞ ρ p∧ρ p=0∧
        (∀ᶠ y in 𝓝 p,ρ y=0↔∃ z : SpaceModel,(h z,z)∈F.source∧F (h z,z)=e y)∧
        (∀ v : TVec p,FutureCausal H.g H.timeDirection p v→
          (0:ℝ)<(mfderiv STModel RModel ρ p v : ℝ))∧
        ∀ w : TVec p,w≠0→mfderiv STModel RModel ρ p w=0→0<H.g p w w := by
  intro e x q G V g xF zH I D HS fut μ μ₀ native
  let J := fderiv ℝ F q
  let B := 1+‖J‖
  have B₀ : 0<B := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have X : x∈e.target := e.map_source P
  let C : ChartCone G e.target V :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
      H.timelike_direction m Subset.rfl
  apply H.actualS1_the_same_native_smooth_graph_at_its_real_finite_face_pays_a_true_ambient_defining_function_and_null_sign
    p m P F h xF zH I HS (μ/B) (div_pos μ₀ B₀)
  intro v unit sq sign
  have v₀ : v≠0 := by
    intro E
    rw [E,norm_zero] at unit
    exact zero_ne_one unit
  have orientation : ChartCausal G V x v :=
    ⟨sq,lt_of_le_of_ne sign (C.pair_ne_zero X v₀ sq (C.time x X))⟩
  let w := fderiv ℝ F.symm x v
  have fw : J w=v := actualS1_true_written_inverse_recovers_the_same_physical_causal_vector F x xF I D v
  have gww : g q w w≤0 := by
    change chartB G (F q) (J w) (J w)≤0
    rw [F.right_inv xF,fw]
    exact sq
  have gwt : g q w (1,0)<0 := by
    change chartB G (F q) (J w) (J (1,0))<0
    rw [F.right_inv xF,fw]
    exact C.future_pair X orientation fut
  have paid := actualS1_true_moved_conormal_margin_homogenizes_to_every_original_future_direction
    (g q) (fderiv ℝ h q.2) μ native w gww gwt
  have budget : 1≤B*‖w‖ := by
    calc
      1=‖J w‖ := by rw [fw,unit]
      _≤‖J‖*‖w‖ := J.le_opNorm _
      _≤B*‖w‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  have lower : (1:ℝ)/B≤‖w‖ := (div_le_iff₀ B₀).mpr (by simpa only [mul_comm] using budget)
  have estimate : μ/B≤μ*‖w‖ := by
    rw [show μ/B=μ*(1/B) by simp [div_eq_mul_inv]]
    exact mul_le_mul_of_nonneg_left lower μ₀.le
  exact estimate.trans paid

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_true_native_cone_margin_at_its_same_finite_face_pays_the_ambient_zero_germ_and_original_null_sign
