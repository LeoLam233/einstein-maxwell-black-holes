import C30RSeatEndsTheOriginalDoubleNullNormalDifferenceAndItsThreeSpatialDirectionsGiveAnOpenLorentzInertiaConditionInTheSpaceOfAllFourMatricesR2
import C30RSeatEndsTheExactSignedNondegenerateSharpCornerOnItsTruePositiveAngularScreenHasItsInvertibleFourGramAndTheStrictInverseOfItsActualLogarithmicTimeCovector
import C30RSeatEndsTheSameGenuineMixedRindlerRoomOwnsItsActualErnstDeformedNormalFormAndFullCoframePricesAtOnceWithoutAddingTheOriginOrRechoosingThePhysicalTensorR3
import C30RSeatEndsTheOrdinaryNormalizedMaterialGaussianOfEveryActuallyCountedPositiveGravityEndPaysItsWholeSignedSharpFamilyWithAllRindlerOrdersInItsOriginalAngularRoomsR2
import C30RTod5TheTrueMixedRindlerMetricAtTheRealOrCompletedAxisSuppliesItsSmoothSymmetricPositiveMaterialScreenR2
import C30RTod5TheActualContinuousCompletedArmHasItsOwnStrictPositiveScreenAtItsMissingVertexFromTheAdjacentPhysicalLorentzMetricR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic ClassificationInput
open scoped BigOperators Matrix ContDiff Manifold
open WedgeEdge
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]
private theorem trueNullScreenBilinearRead (G:Ω→L[ℝ]Ω→L[ℝ]ℝ) (m:ℝ)(v:E):
 let B:=originalCanonicalSharpNullScreenMatrix m G
 chartB (fun _=>B) 0 v v=2*m*v 0*v 1+G (v 2,v 3) (v 2,v 3):=by
 intro B
 let a:Ω:=(1,0)
 let b:Ω:=(0,1)
 have decomp:((v 2,v 3):Ω)=(v 2) • a+(v 3) • b:=by ext <;>simp [a,b]
 have q:G (v 2,v 3) (v 2,v 3)=
    (v 2)*(v 2)*(G a a)+(v 2)*(v 3)*(G a b)+(v 3)*(v 2)*(G b a)+(v 3)*(v 3)*(G b b):=by
   rw [decomp]
   simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul] <;> ring
 rw [q]
 simp [chartB_eval,B,originalCanonicalSharpNullScreenMatrix,Fin.sum_univ_four,a,b] <;> ring

private theorem trueNullScreenInertia (G:Ω→L[ℝ]Ω→L[ℝ]ℝ) (m:ℝ)(mp:0<m)
 (sym:∀v w,G v w=G w v)(pos:∀v,v≠0→0<G v v)
 (det:(originalCanonicalSharpNullScreenMatrix m G).det<0):
 let B:=originalCanonicalSharpNullScreenMatrix m G
 B.transpose=B ∧ (∀i j:Ix4,actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*B i j=B i j) ∧ originalFiniteFaceLorentzInertia B:=by
 intro B
 refine ⟨?_,?_,det,?_,?_⟩
 · ext i j;fin_cases i <;>fin_cases j <;> first | rfl | exact sym _ _
 · have s₀:actualGraphFaceMetricSign (0:Ix4)=(-1:ℝ):=rfl
   have s₁:actualGraphFaceMetricSign (1:Ix4)=(-1:ℝ):=rfl
   have s₂:actualGraphFaceMetricSign (2:Ix4)=(1:ℝ):=rfl
   have s₃:actualGraphFaceMetricSign (3:Ix4)=(1:ℝ):=rfl
   intro i j;fin_cases i <;>fin_cases j <;>norm_num [B,originalCanonicalSharpNullScreenMatrix,s₀,s₁,s₂,s₃]
 · rw [trueNullScreenBilinearRead]
   have r:((eAxis 0-eAxis 1) 2,(eAxis 0-eAxis 1) 3)=(0:Ω):=by ext <;>simp [eAxis]
   rw [r];simp [eAxis];linarith
 · intro v vn eq
   rw [trueNullScreenBilinearRead,←eq]
   by_cases h:(v 2,v 3)=(0:Ω)
   · have h2:v 2=0:=congrArg Prod.fst h
     have h3:v 3=0:=congrArg Prod.snd h
     have v0:v 0≠0:=by
       intro hv;apply vn
       apply PiLp.ext;intro l;fin_cases l
       · exact hv
       · exact eq.symm.trans hv
       · exact h2
       · exact h3
     rw [h];simp only [map_zero,_root_.zero_apply,add_zero]
     nlinarith only [mul_pos mp (sq_pos_of_ne_zero v0)]
   · have pp:=pos _ h
     nlinarith only [pp,mul_nonneg mp.le (sq_nonneg (v 0))]

private theorem trueRankOneCorners
 (K:Matrix Ix4 Ix4 ℝ)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)
 (sym:∀u v,γ u v=γ v u)(pos:∀u,u≠0→0<γ u u)
 (l L p q:ℝ)(hl:0≤l)(lp:0<L)(pp:0<p)(qp:0<q)
 (read:∀j k:Ix4,K j k=L*((eAxis j 0*eAxis k 1+eAxis j 1*eAxis k 0)/2+
     (γ (physicalSharpArmAxis (eAxis j)) (physicalSharpArmAxis (eAxis k))-
     (l*(2-l*(-γ Y Y))/(1-l*(-γ Y Y))^2)*
      γ Y (physicalSharpArmAxis (eAxis j))*γ Y (physicalSharpArmAxis (eAxis k))))):
   K.transpose=K ∧ (∀i j:Ix4,actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*K i j=K i j) ∧ originalFiniteFaceLorentzInertia K:=by
  have zL (w:Ω) : γ ((0,0):Ω) w = 0 := by change γ 0 w=0; simp
  have zR (w:Ω) : γ w ((0,0):Ω) = 0 := by change γ w 0=0; simp
  have eq:K=originalCanonicalSharpNullScreenMatrix (L/2) (L • c30rTod5NativeSharpEndScreen γ Y l):=by
    ext j k
    rw [read]
    fin_cases j <;>fin_cases k <;>
      simp [originalCanonicalSharpNullScreenMatrix,physicalSharpArmAxis,eAxis,c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,
        ContinuousLinearMap.smulRight_apply,zL,zR] <;> ring_nf <;> simp_all
  have J:=c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry γ sym pos Y l hl
  let G:=L • c30rTod5NativeSharpEndScreen γ Y l
  have sy(a b:Ω):G a b=G b a:=by
    change L*(c30rTod5NativeSharpEndScreen γ Y l) a b=L*(c30rTod5NativeSharpEndScreen γ Y l) b a
    rw [J.2.1 a b]
  have po(a:Ω)(an:a≠0):0<G a a:=mul_pos lp (J.2.2.2 a an)
  have det:=(the_actual_rank_one_non_degenerate_normal_model_has_its_true_nonsingular_angular_block_and_the_exact_negative_logarithmic_inverse_for_every_deformation_parameter γ Y sym pos l L (L/2) p q hl lp (half_pos lp) pp qp).1
  rw [eq]
  exact trueNullScreenInertia G (L/2) (half_pos lp) sy po det

theorem the_same_actual_mixed_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y:Ω×C→M}{κ:ℝ}{i:C}(A:OriginalCountedPhysicalRindlerPatch H Y κ i)(B:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (p q:ℝ)(pp:0<p)(qp:0<q):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 ∀s∈Icc (0:ℝ) 1,(B.g s x).transpose=B.g s x ∧ actualGraphFaceMetricPull (B.g s) x=B.g s x ∧ originalFiniteFaceLorentzInertia (B.g s x):=by
 intro x s hs
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ i)
 let v:=physicalSharpArmAxis (B.vel x)
 let l:=(1-s)/(1+s)
 have lm:0≤l:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 have old:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H Y κ A
 obtain ⟨_,_,lp,read⟩:=B.exact_zero s hs
 have val:=trueRankOneCorners (B.g s x) γ v (old.2.1 i A.center) old.2.2 l _ p q lm lp pp qp read
 have zero:actualGraphNormalRadius x=0:=by simp [x,actualGraphNormalRadius,c30rTod5LiftArmScreen,eAxis]
 have fx:actualGraphSpacetimeFaceReflect x=x:=(actualFaceReflectLinear_reads_same x).symm.trans (actualFaceReflectLinear_fixes_axis x zero)
 refine ⟨val.1,?_,val.2.2⟩
 ext j k
 change actualGraphFaceMetricSign j*actualGraphFaceMetricSign k*B.g s (actualGraphSpacetimeFaceReflect x) j k=B.g s x j k
 rw [fx];exact val.2.1 j k


theorem the_same_actual_ordinary_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}{i:C}(A:ActualNativeGaussianFermiWriter H J κ T i)(B:OriginalCountedSignedSharpOrdinaryRoom Qe adm A)
 (p q:ℝ)(pp:0<p)(qp:0<q):
 let x:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 ∀s∈Icc (0:ℝ) 1,(B.g s x).transpose=B.g s x ∧ actualGraphFaceMetricPull (B.g s) x=B.g s x ∧ originalFiniteFaceLorentzInertia (B.g s x):=by
 intro x s hs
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
 have val:=trueRankOneCorners (B.g s x) γ v sy po l _ p q lm lp pp qp read
 have zero:actualGraphNormalRadius x=0:=by simp [x,actualGraphNormalRadius,c30rTod5LiftArmScreen,eAxis]
 have fx:actualGraphSpacetimeFaceReflect x=x:=(actualFaceReflectLinear_reads_same x).symm.trans (actualFaceReflectLinear_fixes_axis x zero)
 refine ⟨val.1,?_,val.2.2⟩
 ext j k
 change actualGraphFaceMetricSign j*actualGraphFaceMetricSign k*B.g s (actualGraphSpacetimeFaceReflect x) j k=B.g s x j k
 rw [fx];exact val.2.1 j k
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_mixed_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter
#print axioms EMClassification.C30RSeatEnds.the_same_actual_ordinary_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter
