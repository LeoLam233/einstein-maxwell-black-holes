import C30RSeatEndsTheTrueFourDimensionalDerivativesOfAnyFinitePhysicalFieldPortfolioLiftToTheirOwnSuccessiveValueAndDerivativePairsWithoutLosingTheOriginalAnnularPriceR2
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


/-- Both original and limiting words and their differences, uniformly over
the same physical set. The index permits both the dilation and the compact
deformation parameter to vary. -/
def OriginalSharpAnnularJetControl {P X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
 (S:Set E)(ε:P→ℝ)(f h:P→E→X):Prop:=
 ∀I:List Ix4,∃B≥0,∃C≥0,∀p:P,∀z∈S,
   ‖originalSharpAnnularVectorJet I (f p) z‖≤B ∧ ‖originalSharpAnnularVectorJet I (h p) z‖≤B ∧
   ‖originalSharpAnnularVectorJet I (f p) z-originalSharpAnnularVectorJet I (h p) z‖≤C*ε p

theorem the_original_compact_deformation_jet_prices_are_preserved_when_the_actual_family_and_all_its_limiting_values_are_lifted_with_the_same_directional_derivative
 {P X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X](S:Set E)(ε:P→ℝ)(en:∀p,0≤ε p)(O:P→Set E)
 (oo:∀p,IsOpen (O p))(live:∀p,S⊆O p)(f h:P→E→X)(fs:∀p,ContDiffOn ℝ ∞ (f p) (O p))(hs:∀p,ContDiffOn ℝ ∞ (h p) (O p))
 (control:OriginalSharpAnnularJetControl S ε f h)(i:Ix4):
 let D:=fun (a:E→X) z=>(a z,originalSharpAnnularVectorJet [i] a z)
 OriginalSharpAnnularJetControl S ε (fun p=>D (f p)) (fun p=>D (h p)):=by
 intro D I
 obtain ⟨B,Bp,C,Cp,body⟩:=control I
 obtain ⟨L,Lp,A,Ap,jet⟩:=control (I++[i])
 have split(a:E→X)(p:P)(smooth:ContDiffOn ℝ ∞ a (O p))(z:E)(hz:z∈S):
    originalSharpAnnularVectorJet I (D a) z=(originalSharpAnnularVectorJet I a z,originalSharpAnnularVectorJet (I++[i]) a z):=by
  rw [original_sharp_annular_vector_words_append I [i] a]
  exact original_sharp_annular_vector_words_read_the_two_actual_field_inputs (O p) (oo p) a _ smooth
    (original_sharp_annular_vector_words_keep_true_smoothness _ (oo p) a smooth [i]) I (live p hz)
 refine ⟨max B L,Bp.trans (le_max_left _ _),max C A,Cp.trans (le_max_left _ _),?_⟩
 intro p z hz
 rw [split (f p) p (fs p) z hz,split (h p) p (hs p) z hz]
 obtain ⟨Bf,Bh,Be⟩:=body p z hz
 obtain ⟨Lf,Lh,Le⟩:=jet p z hz
 simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
 exact ⟨max_le (Bf.trans (le_max_left _ _)) (Lf.trans (le_max_right _ _)),
   max_le (Bh.trans (le_max_left _ _)) (Lh.trans (le_max_right _ _)),
   max_le (Be.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (en p)))
          (Le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (en p)))⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_compact_deformation_jet_prices_are_preserved_when_the_actual_family_and_all_its_limiting_values_are_lifted_with_the_same_directional_derivative
