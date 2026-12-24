import C30RSeatEndsTheSameOriginalExtremeEndHasEveryScaledSpacetimeJetOfItsThreeLiteralRatioNormalizedADMPotentialsAtItsOwnCompactAnnulusWithItsRealCorotatingClockAndMaterialAngleR4
import C30RSeatEndsTheActualRescaledAnnulusSharesItsCompactSlabJetRatesWithEveryTrueTimeOnTheSameSpatialAnnulusBecauseThePhysicalPeriodShrinksToZeroR2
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


/-- The native four-column word, also for a tuple of actual fields. -/
def originalSharpAnnularVectorJet {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]:
 List Ix4→(E→X)→E→X
 | [],f=>f
 | i::I,f=>fun z=>fderiv ℝ (originalSharpAnnularVectorJet I f) z (eAxis i)

theorem original_sharp_scalar_annular_vector_word_is_its_true_four_column_word
 (I:List Ix4)(f:E→ℝ):originalSharpAnnularVectorJet I f=gncActualOrdinaryWord I f:=by
 induction I with
 | nil=>rfl
 | cons i I ih=>change (fun z=>fderiv ℝ (originalSharpAnnularVectorJet I f) z (eAxis i))=_;rw [ih];rfl

section
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
local notation "W" => originalSharpAnnularVectorJet

theorem original_sharp_annular_vector_words_append (I J:List Ix4)(f:E→X):
 W (I++J) f=W I (W J f):=by
 induction I with
 | nil=>rfl
 | cons i I ih=>change (fun z=>fderiv ℝ (W (I++J) f) z (eAxis i))=_;rw [ih];rfl

theorem original_sharp_annular_vector_words_keep_true_smoothness (O:Set E)(oo:IsOpen O)
 (f:E→X)(sm:ContDiffOn ℝ ∞ f O)(I:List Ix4):ContDiffOn ℝ ∞ (W I f) O:=by
 induction I with
 | nil=>exact sm
 | cons i I ih=>
   intro z hz
   have q:=(ih.contDiffAt (oo.mem_nhds hz)).fderiv_right (m:=∞) (by simp)
   exact (q.clm_apply contDiffAt_const).contDiffWithinAt

theorem original_sharp_annular_vector_words_agree_on_the_actual_open_room (O:Set E)(oo:IsOpen O)
 (f g:E→X)(hp:EqOn f g O)(I:List Ix4):EqOn (W I f) (W I g) O:=by
 induction I with
 | nil=>exact hp
 | cons i I ih=>
   intro z hz
   have e:W I f=ᶠ[𝓝 z]W I g:=(oo.eventually_mem hz).mono fun _ hy=>ih hy
   exact congrArg (fun L:E→L[ℝ]X=>L (eAxis i)) e.fderiv_eq

theorem original_sharp_annular_vector_words_read_the_two_actual_field_inputs
 {Z₁:Type*}[NormedAddCommGroup Z₁][NormedSpace ℝ Z₁]
 (O:Set E)(oo:IsOpen O)(f:E→X)(g:E→Z₁)(fs:ContDiffOn ℝ ∞ f O)(gs:ContDiffOn ℝ ∞ g O)(I:List Ix4):
 EqOn (W I (fun z=>(f z,g z))) (fun z=>(W I f z,W I g z)) O:=by
 induction I with
 | nil=>intro _ _;rfl
 | cons i I ih=>
   intro z hz
   have e:W I (fun w=>(f w,g w))=ᶠ[𝓝 z]fun w=>(W I f w,W I g w):=(oo.eventually_mem hz).mono fun _ hy=>ih hy
   have a:=((original_sharp_annular_vector_words_keep_true_smoothness O oo f fs I).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp)
   have b:=((original_sharp_annular_vector_words_keep_true_smoothness O oo g gs I).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp)
   change fderiv ℝ _ z (eAxis i)=_
   rw [e.fderiv_eq,(a.hasFDerivAt.prodMk b.hasFDerivAt).fderiv];rfl

theorem original_sharp_annular_difference_of_native_words_is_exactly_the_word_of_the_actual_difference
 (O:Set E)(oo:IsOpen O)(f g:E→X)(fs:ContDiffOn ℝ ∞ f O)(gs:ContDiffOn ℝ ∞ g O)(I:List Ix4):
 EqOn (W I (f-g)) (fun z=>W I f z-W I g z) O:=by
 induction I with
 | nil=>intro _ _;rfl
 | cons i I ih=>
   intro z hz
   have e:W I (f-g)=ᶠ[𝓝 z](W I f-W I g):=(oo.eventually_mem hz).mono fun _ hy=>ih hy
   have a:=((original_sharp_annular_vector_words_keep_true_smoothness O oo f fs I).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp)
   have b:=((original_sharp_annular_vector_words_keep_true_smoothness O oo g gs I).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp)
   change fderiv ℝ _ z (eAxis i)=_
   rw [e.fderiv_eq,(a.hasFDerivAt.sub b.hasFDerivAt).fderiv];rfl

end
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.original_sharp_annular_vector_words_read_the_two_actual_field_inputs
#print axioms EMClassification.C30RSeatEnds.original_sharp_annular_difference_of_native_words_is_exactly_the_word_of_the_actual_difference
