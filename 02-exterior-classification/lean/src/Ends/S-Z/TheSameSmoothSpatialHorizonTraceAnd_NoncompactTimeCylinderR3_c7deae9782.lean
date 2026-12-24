import C30RSeatEndsTheTruePhysicalWordsAndTheirLinearScaledErrorsStayUniformWhenTheFourDimensionalFieldsAreAugmentedByOneMoreOfTheirOriginalSpatialOrTimeDerivativesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]


local notation "W" => originalSharpAnnularVectorJet

def originalSharpTrueSpatialJet {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
 (π:E→L[ℝ]X):List Ix4→(X→ℝ)→X→ℝ
 | [],f=>f
 | i::I,f=>fun z=>fderiv ℝ (originalSharpTrueSpatialJet π I f) z (π (eAxis i))

theorem on_the_unchanged_true_four_time_cylinder_every_spatial_limiting_word_reads_the_same_derivative_on_the_compact_physical_footprint
 {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X](π:E→L[ℝ]X)(U:Set X)(uo:IsOpen U)
 (h:X→ℝ)(hc:ContDiffOn ℝ ∞ h U)(I:List Ix4):
 ContDiffOn ℝ ∞ (originalSharpTrueSpatialJet π I h) U ∧
 EqOn (W I (h∘π)) ((originalSharpTrueSpatialJet π I h) ∘ π) (π ⁻¹' U):=by
 induction I with
 | nil=>exact ⟨hc,fun _ _=>rfl⟩
 | cons i I ih=>
  refine ⟨?_,?_⟩
  · intro q hq
    exact (((ih.1.contDiffAt (uo.mem_nhds hq)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  · intro z hz
    have o:IsOpen (π ⁻¹' U):=uo.preimage π.continuous
    have e:W I (h∘π)=ᶠ[𝓝 z](originalSharpTrueSpatialJet π I h)∘π:=(o.eventually_mem hz).mono (fun _ hy=>ih.2 hy)
    let d:=originalSharpTrueSpatialJet π I h
    have dd:=((ih.1.contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (W I (h∘π)) z (eAxis i)=fderiv ℝ d (π z) (π (eAxis i))
    rw [e.fderiv_eq,(dd.comp z π.hasFDerivAt).fderiv];rfl

theorem the_original_uniform_annulus_errors_to_a_genuine_smooth_spatial_trace_control_each_jet_of_both_families_for_all_true_times
 {P X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X](π:E→L[ℝ]X)(U K:Set X)(uo:IsOpen U)(kc:IsCompact K)(ku:K⊆U)
 (h:X→ℝ)(hc:ContDiffOn ℝ ∞ h U)(h₀:E→ℝ)(germ:EqOn h₀ (h∘π) (π ⁻¹' U))
 (ε:P→ℝ)(en:∀p,ε p∈Icc (0:ℝ) 1)(f:P→E→ℝ)(O:P→Set E)(oo:∀p,IsOpen (O p))(live:∀p,π ⁻¹' K⊆O p)(fs:∀p,ContDiffOn ℝ ∞ (f p) (O p))
 (price:∀I:List Ix4,∃C≥0,∀p,∀z,π z∈K→
 |gncActualOrdinaryWord I (fun q=>f p q-h₀ q) z|≤C*ε p):
 OriginalSharpAnnularJetControl (π ⁻¹' K) ε f (fun _=>h₀):=by
 intro I
 let V:=π ⁻¹' U
 have vo:IsOpen V:=uo.preimage π.continuous
 have hs:ContDiffOn ℝ ∞ h₀ V:=(hc.comp π.contDiff.contDiffOn (fun _ h=>h)).congr germ
 obtain ⟨ms,reads⟩:=on_the_unchanged_true_four_time_cylinder_every_spatial_limiting_word_reads_the_same_derivative_on_the_compact_physical_footprint π U uo h hc I
 have eq:=original_sharp_annular_vector_words_agree_on_the_actual_open_room V vo h₀ (h∘π) germ I
 obtain ⟨m,u⟩:=(kc.image_of_continuousOn ((ms.continuousOn.mono ku).abs)).bddAbove
 let M:=max 0 m
 have mp:0≤M:=le_max_left _ _
 obtain ⟨C,cp,us⟩:=price I
 refine ⟨M+C,add_nonneg mp cp,C,cp,?_⟩
 intro p z hz
 have zO:z∈V:=ku hz
 have lim:‖W I h₀ z‖≤M:=by
   rw [eq zO,reads zO,Real.norm_eq_abs]
   exact (u (mem_image_of_mem _ hz)).trans (le_max_right _ _)
 have dif:=original_sharp_annular_difference_of_native_words_is_exactly_the_word_of_the_actual_difference (V∩O p) (vo.inter (oo p)) (f p) h₀ ((fs p).mono inter_subset_right) (hs.mono inter_subset_left) I ⟨zO,live p hz⟩
 change W I (f p-h₀) z=W I (f p) z-W I h₀ z at dif
 have er:‖W I (f p) z-W I h₀ z‖≤C*ε p:=by
   rw [←dif,original_sharp_scalar_annular_vector_word_is_its_true_four_column_word,Real.norm_eq_abs];exact us p z hz
 have b:C*ε p≤C:=(mul_le_mul_of_nonneg_left (en p).2 cp).trans_eq (mul_one _)
 exact ⟨(norm_le_norm_sub_add (W I (f p) z) (W I h₀ z)).trans (by linarith only [er,b,lim]),lim.trans (le_add_of_nonneg_right cp),er⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_uniform_annulus_errors_to_a_genuine_smooth_spatial_trace_control_each_jet_of_both_families_for_all_true_times
