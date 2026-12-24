import C30RSeatEndsTheExactSignedNondegenerateSharpCornerOnItsTruePositiveAngularScreenHasItsInvertibleFourGramAndTheStrictInverseOfItsActualLogarithmicTimeCovector
import C30RSeatEndsTheSameGenuineMixedRindlerRoomOwnsItsActualErnstDeformedNormalFormAndFullCoframePricesAtOnceWithoutAddingTheOriginOrRechoosingThePhysicalTensorR3
import C30RSeatEndsTheOrdinaryNormalizedMaterialGaussianOfEveryActuallyCountedPositiveGravityEndPaysItsWholeSignedSharpFamilyWithAllRindlerOrdersInItsOriginalAngularRoomsR2
import C30RTod5TheTrueMixedRindlerMetricAtTheRealOrCompletedAxisSuppliesItsSmoothSymmetricPositiveMaterialScreenR2
import C30RTod5TheActualContinuousCompletedArmHasItsOwnStrictPositiveScreenAtItsMissingVertexFromTheAdjacentPhysicalLorentzMetricR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic ClassificationInput
open scoped BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]
private theorem fixed_rank
 (K:Matrix Ix4 Ix4 ℝ)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)
 (sym:∀u v,γ u v=γ v u)(pos:∀u,u≠0→0<γ u u)
 (l L p q:ℝ)(hl:0≤l)(lp:0<L)(pp:0<p)(qp:0<q)
 (read:∀j k:Ix4,K j k=L*((eAxis j 0*eAxis k 1+eAxis j 1*eAxis k 0)/2+
     (γ (physicalSharpArmAxis (eAxis j)) (physicalSharpArmAxis (eAxis k))-
     (l*(2-l*(-γ Y Y))/(1-l*(-γ Y Y))^2)*
      γ Y (physicalSharpArmAxis (eAxis j))*γ Y (physicalSharpArmAxis (eAxis k))))):
   K.det<0 ∧ let a:=originalCanonicalSharpLogCovector p q
     a ⬝ᵥ (K⁻¹ *ᵥ a)= -(2*p*q/(L/2)) ∧ a ⬝ᵥ (K⁻¹ *ᵥ a)<0:=by
  have zL (w:Ω) : γ ((0,0):Ω) w = 0 := by change γ 0 w=0; simp
  have zR (w:Ω) : γ w ((0,0):Ω) = 0 := by change γ w 0=0; simp
  have eq:K=originalCanonicalSharpNullScreenMatrix (L/2) (L • c30rTod5NativeSharpEndScreen γ Y l):=by
    ext j k
    rw [read]
    fin_cases j <;>fin_cases k <;>
      simp [originalCanonicalSharpNullScreenMatrix,physicalSharpArmAxis,eAxis,c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,
        ContinuousLinearMap.smulRight_apply,zL,zR] <;> ring_nf <;> simp_all
  rw [eq]
  exact the_actual_rank_one_non_degenerate_normal_model_has_its_true_nonsingular_angular_block_and_the_exact_negative_logarithmic_inverse_for_every_deformation_parameter γ Y sym pos l L (L/2) p q hl lp (half_pos lp) pp qp

theorem the_same_signed_sharp_tensor_of_each_true_mixed_rindler_room_has_its_genuine_negative_model_dual_clock_on_its_unreplaced_physical_angular_screen
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y:Ω×C→M}{κ:ℝ}{i:C}(A:OriginalCountedPhysicalRindlerPatch H Y κ i)(B:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (p q:ℝ)(pp:0<p)(qp:0<q):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 let a:=originalCanonicalSharpLogCovector p q
 ∀s∈Icc (0:ℝ) 1,(B.g s x).det<0 ∧ a ⬝ᵥ ((B.g s x)⁻¹ *ᵥ a)<0:=by
 intro x a s hs
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ i)
 let v:=physicalSharpArmAxis (B.vel x)
 let l:=(1-s)/(1+s)
 have lm:0≤l:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 have old:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H Y κ A
 obtain ⟨_,_,lp,read⟩:=B.exact_zero s hs
 have val:=fixed_rank (B.g s x) γ v (old.2.1 i A.center) old.2.2 l _ p q lm lp pp qp read
 exact ⟨val.1,val.2.2⟩

theorem the_same_signed_sharp_tensor_of_each_true_ordinary_material_arm_has_its_genuine_negative_model_dual_clock_on_the_real_unreplaced_gaussian_angular_screen
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}{i:C}(A:ActualNativeGaussianFermiWriter H J κ T i)(B:OriginalCountedSignedSharpOrdinaryRoom Qe adm A)
 (p q:ℝ)(pp:0<p)(qp:0<q):
 let x:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 let a:=originalCanonicalSharpLogCovector p q
 ∀s∈Icc (0:ℝ) 1,(B.g s x).det<0 ∧ a ⬝ᵥ ((B.g s x)⁻¹ *ᵥ a)<0:=by
 intro x a s hs
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G ((chartAt Ω i) i)
 let v:=physicalSharpArmAxis (B.vel x)
 let l:=(1-s)/(1+s)
 have lm:0≤l:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 obtain ⟨_,_,_,_,_,_,sym⟩:=A.form
 have sy(a b:Ω):γ a b=γ b a:=by
   change chartB A.G x (c30rTod5LiftArmScreen a) (c30rTod5LiftArmScreen b)=chartB A.G x (c30rTod5LiftArmScreen b) (c30rTod5LiftArmScreen a)
   rw [chartB_eval,chartB_eval,Finset.sum_comm]
   congr 1;funext j;apply Finset.sum_congr rfl;intro k _
   rw [sym x k j,mul_comm ((c30rTod5LiftArmScreen a) k) ((c30rTod5LiftArmScreen b) j)]
 have po:= (c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A).1
 obtain ⟨_,_,lp,read⟩:=B.exact_zero s hs
 have val:=fixed_rank (B.g s x) γ v sy po l _ p q lm lp pp qp read
 exact ⟨val.1,val.2.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_signed_sharp_tensor_of_each_true_mixed_rindler_room_has_its_genuine_negative_model_dual_clock_on_its_unreplaced_physical_angular_screen
#print axioms EMClassification.C30RSeatEnds.the_same_signed_sharp_tensor_of_each_true_ordinary_material_arm_has_its_genuine_negative_model_dual_clock_on_the_real_unreplaced_gaussian_angular_screen
