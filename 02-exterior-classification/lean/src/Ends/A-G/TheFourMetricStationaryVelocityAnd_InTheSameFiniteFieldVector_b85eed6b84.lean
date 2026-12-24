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

theorem the_true_native_four_dimensional_word_of_a_finite_tuple_reads_every_genuine_coordinate_jet
 {ι:Type*}[Fintype ι](U:Set E)(uo:IsOpen U)(f:ι→E→ℝ)(sm:∀a,ContDiffOn ℝ ∞ (f a) U)(I:List Ix4):
 EqOn (W I (fun z a=>f a z)) (fun z a=>W I (f a) z) U:=by
 induction I with
 | nil=>intro z hz;rfl
 | cons i I ih=>
   intro z hz
   have eq:W I (fun w a=>f a w)=ᶠ[𝓝 z]fun w a=>W I (f a) w:=(uo.eventually_mem hz).mono fun _ h=>ih h
   have diff:∀a,DifferentiableAt ℝ (W I (f a)) z:=fun a=>
     ((original_sharp_annular_vector_words_keep_true_smoothness U uo (f a) (sm a) I).contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp)
   change fderiv ℝ (W I _) z (eAxis i)=_
   rw [eq.fderiv_eq,fderiv_pi diff];rfl

theorem the_original_pointwise_compact_jet_estimates_for_all_slots_of_a_finite_physical_field_book_assemble_on_the_same_annulus
 {P ι:Type*}[Fintype ι](S:Set E)(step:P→ℝ)(en:∀p,0≤step p)(O:P→Set E)(oo:∀p,IsOpen (O p))(live:∀p,S⊆O p)
 (f h:ι→P→E→ℝ)(fs:∀a p,ContDiffOn ℝ ∞ (f a p) (O p))(hs:∀a p,ContDiffOn ℝ ∞ (h a p) (O p))
 (control:∀a,OriginalSharpAnnularJetControl S step (f a) (h a)):
 OriginalSharpAnnularJetControl S step (fun p z a=>f a p z) (fun p z a=>h a p z):=by
 classical
 intro I
 choose B b0 C c0 price using fun a=>control a I
 let U:=∑a,B a
 let V:=∑a,C a
 have bp:0≤U:=Finset.sum_nonneg fun a _=>b0 a
 have cp:0≤V:=Finset.sum_nonneg fun a _=>c0 a
 have ub(a:ι):B a≤U:=Finset.single_le_sum (fun j _=>b0 j) (Finset.mem_univ a)
 have uc(a:ι):C a≤V:=Finset.single_le_sum (fun j _=>c0 j) (Finset.mem_univ a)
 refine ⟨U,bp,V,cp,?_⟩
 intro p z hz
 rw [the_true_native_four_dimensional_word_of_a_finite_tuple_reads_every_genuine_coordinate_jet (O p) (oo p) _ (fun a=>fs a p) I (live p hz),
   the_true_native_four_dimensional_word_of_a_finite_tuple_reads_every_genuine_coordinate_jet (O p) (oo p) _ (fun a=>hs a p) I (live p hz)]
 refine ⟨(pi_norm_le_iff_of_nonneg bp).2 (fun a=>(price a p z hz).1.trans (ub a)),
   (pi_norm_le_iff_of_nonneg bp).2 (fun a=>(price a p z hz).2.1.trans (ub a)),
   (pi_norm_le_iff_of_nonneg (mul_nonneg cp (en p))).2 ?_⟩
 intro a
 exact (price a p z hz).2.2.trans (mul_le_mul_of_nonneg_right (uc a) (en p))

theorem every_positive_order_true_spacetime_directional_word_of_a_constant_end_parameter_vanishes
 {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X](I:List Ix4)(j:Ix4)(x:X):
 W (j::I) (fun _=>x)=(fun _=>0):=by
 induction I generalizing j with
 | nil=>funext z;change fderiv ℝ (fun _:E=>x) z (eAxis j)=0;simp
 | cons i I ih=>funext z;change fderiv ℝ (W (i::I) (fun _=>x)) z (eAxis j)=0;rw [ih i];simp

theorem the_same_physical_deformation_parameter_contributes_only_its_original_zeroth_jet
 {P:Type*}(S:Set E)(step:P→ℝ)(s:P→ℝ)(bound:ℝ)(bp:0≤bound)(bounded:∀p,|s p|≤bound):
 OriginalSharpAnnularJetControl S step (fun p _=>s p) (fun p _=>s p):=by
 intro I
 refine ⟨bound,bp,0,le_rfl,?_⟩
 intro p z hz
 cases I with
 | nil=>simpa [originalSharpAnnularVectorJet,Real.norm_eq_abs] using bounded p
 | cons j I=>simp [every_positive_order_true_spacetime_directional_word_of_a_constant_end_parameter_vanishes,bp]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_pointwise_compact_jet_estimates_for_all_slots_of_a_finite_physical_field_book_assemble_on_the_same_annulus
#print axioms EMClassification.C30RSeatEnds.the_same_physical_deformation_parameter_contributes_only_its_original_zeroth_jet
