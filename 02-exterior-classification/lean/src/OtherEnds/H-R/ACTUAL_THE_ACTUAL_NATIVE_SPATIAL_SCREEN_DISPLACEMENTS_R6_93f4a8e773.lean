import TOD6_OTHER_END_ACTUAL_EACH_TRUE_NATIVE_PAIR_OF_TUBE_COLUMNS_THAT_HAS_A_CONSTANT_INNER_PRODUCT_ON_THE_REAL_AXIS_STAYS_UNIFORMLY_CLOSE_TO_THAT_VALUE_ON_ONE_THREE_PARAMETER_DISK_FOR_THE_ROUGH_COMPACT_FAMILY
import TOD6_OTHER_END_ACTUAL_AT_EACH_REAL_MARKED_AXIS_POINT_THE_SPATIAL_TWO_BY_TWO_BLOCK_OF_THE_TRUE_PHYSICAL_SECOND_EXPONENTIAL_METRIC_IS_EXACTLY_THE_ORIGINAL_ORTHONORMAL_SCREEN_GRAM_MATRIX_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The native longitudinal scalar has a uniform second radial derivative
bound throughout one true chart selected *before* traversing an entire
segment of launches. Roughness of the compact frame labels costs no jets. -/

theorem actual_real_two_by_two_Gram_price_of_a_small_physical_perturbation
    (a b c u v:ℝ) (ha:|a-1|<(1/8:ℝ)) (hb:|b-1|<(1/8:ℝ)) (hc:|c|<(1/8:ℝ)):
    (u^2+v^2)/2≤a*u^2+2*c*u*v+b*v^2 ∧ a*u^2+2*c*u*v+b*v^2≤2*(u^2+v^2) := by
  have aa:=abs_lt.mp ha
  have bb:=abs_lt.mp hb
  have h₁:(7/8:ℝ)≤a:=by linarith
  have h₂:(7/8:ℝ)≤b:=by linarith
  have h₃:a≤(9/8:ℝ):=by linarith
  have h₄:b≤(9/8:ℝ):=by linarith
  have huv:|u| * |v|≤(u^2+v^2)/2:=by nlinarith [sq_nonneg (|u| - |v|),sq_abs u,sq_abs v]
  have hcv:|2*c*u*v|≤(u^2+v^2)/8:=by
    calc
      |2*c*u*v| = 2* |c| * (|u| * |v|) := by rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)];ring
      _ ≤ 2*(1/8:ℝ)*((u^2+v^2)/2) := mul_le_mul (mul_le_mul_of_nonneg_left hc.le (by norm_num)) huv (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hCross:=abs_le.mp hcv
  have u₁:=mul_le_mul_of_nonneg_right h₁ (sq_nonneg u)
  have v₁:=mul_le_mul_of_nonneg_right h₂ (sq_nonneg v)
  have u₂:=mul_le_mul_of_nonneg_right h₃ (sq_nonneg u)
  have v₂:=mul_le_mul_of_nonneg_right h₄ (sq_nonneg v)
  constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]

theorem ClassificationInput.other_end_actual_uniform_coercivity_of_the_original_spatial_metric_entries_on_a_true_compact_tube_from_the_same_orthonormal_axis
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (γ:P→ℝ→M) (hγ:∀ x,Continuous (γ x)) (hb:Continuous (fun x:P => γ x 0))
    (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ j:M,∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) u)
    (hSc:∀ x:P,let p:=γ x 0;LightScreen (H.g p) (L p) (E x 0 0) (E x 1 0))
    (hPair:∀ x:P,let p:=γ x 0;H.g p (L p) (W p)≠0)
    (hState:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hDyn:∀ x:P,∀ j:M,∀ t:ℝ,γ x t∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ x) L (E x) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t))
    (hAt:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E):
    ∃ δ>0,∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ y:P,
      let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      let q:OriginalGeneratorTubeParameters:=(w.1,(w.2,0))
      let T:=mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ q
      let X:=T (0,((1,0),0))
      let Y:=T (0,((0,1),0))
      let Q:=H.g (Ψ q)
      ∀ u v:ℝ,(u^2+v^2)/2≤Q X X*u^2+2*Q X Y*u*v+Q Y Y*v^2 ∧ Q X X*u^2+2*Q X Y*u*v+Q Y Y*v^2≤2*(u^2+v^2) := by
  let X:OriginalGeneratorTubeParameters:=(0,((1,0),0))
  let Y:OriginalGeneratorTubeParameters:=(0,((0,1),0))
  have h0:=H.other_end_actual_at_zero_height_and_zero_spatial_displacement_the_real_physical_spatial_block_is_the_orthonormal_Gram_matrix_of_its_own_screen γ L W E hAt hSc
  obtain ⟨a,ha,A⟩:=H.other_end_actual_any_two_genuine_columns_with_fixed_scalar_on_the_marked_axis_have_a_uniform_intrinsic_metric_neighborhood_for_every_tolerance
    X X γ hγ hb L W E hW hSc hPair hState hDyn 1 (1/8) (by norm_num) (fun y => (h0 y).1)
  obtain ⟨b,hb',B⟩:=H.other_end_actual_any_two_genuine_columns_with_fixed_scalar_on_the_marked_axis_have_a_uniform_intrinsic_metric_neighborhood_for_every_tolerance
    Y Y γ hγ hb L W E hW hSc hPair hState hDyn 1 (1/8) (by norm_num) (fun y => (h0 y).2.1)
  obtain ⟨c,hc,C⟩:=H.other_end_actual_any_two_genuine_columns_with_fixed_scalar_on_the_marked_axis_have_a_uniform_intrinsic_metric_neighborhood_for_every_tolerance
    X Y γ hγ hb L W E hW hSc hPair hState hDyn 0 (1/8) (by norm_num) (fun y => (h0 y).2.2)
  refine ⟨min a (min b c),lt_min ha (lt_min hb' hc),?_⟩
  intro w hw y
  dsimp only
  intro u v
  apply actual_real_two_by_two_Gram_price_of_a_small_physical_perturbation
  · exact A w (hw.trans_le (min_le_left _ _)) y
  · exact B w ((hw.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)) y
  · simpa only [sub_zero] using C w ((hw.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)) y
end
end EMClassification
#print axioms EMClassification.actual_real_two_by_two_Gram_price_of_a_small_physical_perturbation
#print axioms EMClassification.ClassificationInput.other_end_actual_uniform_coercivity_of_the_original_spatial_metric_entries_on_a_true_compact_tube_from_the_same_orthonormal_axis
