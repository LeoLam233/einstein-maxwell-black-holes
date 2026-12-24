import C30RSeatEndsTheGenuineOpenWedgeReturnOnAMissingArmGivesTheSharpEvenQuadraticAndOddLinearRemaindersOfEveryActualCoframeWordOnCompactAngularPiecesR3
import C30RSeatEndsBothOriginalFieldsOnAMovingCompletedArmAgreeUpToTheClosedCornerByTheirTruePositiveWedgeWithoutAnyOriginalSpacetimePointAtAnOmittedOriginR4
import C30RSeatEndsEveryTrueNamedOrdinaryArmOfTheSamePartlyMissingOriginalComponentOwnsItsWholeMaterialProductRadiusRootAndEverySuchCutEventIsTheTruePhysicalStationaryTranslateOfItsVerySameGluedNormalReaderR3
import Mathlib.Topology.MetricSpace.Thickening
open Set Filter Function Metric TopologicalSpace
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) ∞ C]

private theorem scaleColumns(a:ℝ)(i:Ix4):gncActualFourQuadrantBoostCL a (eAxis i)=actualFaceBoostScalar a i • eAxis i:=by
 have e:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a 0
 rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a 0).fderiv] at e
 fin_cases i
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.2

def originalChargedAllOrderDiagonalPrices(κ:ℝ)(g:Cov2)(K:Set E)(w:ℝ):Prop:=
 ∀I:List Ix4,∀i j:Ix4,
 let m:ℝ:=((actualFaceBoostExponent i+actualFaceBoostExponent j:ℤ):ℝ)
 let u:=originalMixedPhysicalCoframeWord κ m I (fun z=>g z i j)
 ∃B≥0,∀y∈K,∀t∈Icc (0:ℝ) w,let z:=y+t • (eAxis 0+eAxis 1)
 (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j=1→|u z-u y|≤B*t^2) ∧
 (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j≠1→|u z|≤B*t)

/-- The positive physical flight, not a postulated return for either
tensor, gives every word on one common material strip. Only its open
positive quadrant is read in the original Lorentz manifold. -/
theorem the_same_named_Gaussian_arm_and_its_genuine_exterior_stationary_step_pay_all_diagonal_words_of_both_original_fields_on_one_common_positive_strip
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T t₀:ℝ)(kp:0<κ)(tp:0<T)(i:C)
 (A:ActualNativeGaussianFermiWriter H J κ T i)
 (period:∀r t y,J r (t,y)∈H.outside→J r (t+T,y)=H.flow.eval t₀ (J r (t,y)))
 (K:Set E)(kc:IsCompact K)(sub:K⊆A.O)(axis:∀y∈K,y 0=0 ∧ y 1=0):
 ∃w>0,(∀y∈K,∀t∈Icc (0:ℝ) w,y+t • (eAxis 0+eAxis 1)∈A.O) ∧
 originalChargedAllOrderDiagonalPrices κ A.G K w ∧ originalChargedAllOrderDiagonalPrices κ A.F K w:=by
 let a:=Real.exp (κ*T)
 have gt:1<a:=Real.one_lt_exp_iff.mpr (mul_pos kp tp)
 have ap:0<a:=Real.exp_pos _
 let B:=gncActualFourQuadrantBoostCL a
 let V:Set E:=(A.O:Set E)∩B ⁻¹' (A.O:Set E)
 let X:=actualArmSpacetimeRead J κ i
 have vo:IsOpen V:=A.O.isOpen.inter (A.O.isOpen.preimage B.continuous)
 have pos(z:E):let q:=B z; q 0=a*z 0 ∧ q 1=z 1/a ∧ q 2=z 2 ∧ q 3=z 3:=by
   rw [show B z=gncActualFourQuadrantBoost a z from gnc_actual_four_quadrant_boost_is_same_linear_map a z]
   exact gnc_actual_four_quadrant_boost_reads_all_coordinates a z
 have left(z:E)(zv:z∈V)(h₀:0<z 0)(h₁:0<z 1):
   PhysicalRegularAt X (B z) ∧ PhysicalRegularAt X z:=by
   obtain ⟨h1,h2,_,_⟩:=pos z
   exact ⟨(A.raw (B z) zv.2 (by rw [h1];positivity) (by rw [h2];positivity)).1,(A.raw z zv.1 h₀ h₁).1⟩
 have raw(z:E)(zv:z∈V)(h₀:0<z 0)(h₁:0<z 1):
   A.G (B z)=restMassActualNativeSpacetimeTensorPull X H.g (B z) ∧
   A.F (B z)=restMassActualNativeSpacetimeTensorPull X H.F (B z) ∧
   A.G z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ A.F z=restMassActualNativeSpacetimeTensorPull X H.F z:=by
   obtain ⟨h1,h2,_,_⟩:=pos z
   have next:=A.raw (B z) zv.2 (by rw [h1];positivity) (by rw [h2];positivity)
   exact ⟨next.2.2.1,next.2.2.2,(A.raw z zv.1 h₀ h₁).2.2⟩
 have step(z:E)(zv:z∈V)(h₀:0<z 0)(h₁:0<z 1):X (B z)=H.flow.eval t₀ (X z):=by
   obtain ⟨z0,z1,z2,z3⟩:=pos z
   have r:κ*(a*z 0)*(z 1/a)/2=κ*z 0*z 1/2:=by field_simp [ap.ne'] <;> ring
   have t:Real.log (a*z 0)/κ=Real.log (z 0)/κ+T:=by
     rw [Real.log_mul ap.ne' h₀.ne',show Real.log a=κ*T from Real.log_exp _]
     field_simp [kp.ne'];ring
   change J (κ*B z 0*B z 1/2) (Real.log (B z 0)/κ,(chartAt Y i).symm (B z 2,B z 3))=_
   rw [z0,z1,z2,z3,r,t]
   exact period _ _ _ (A.raw z zv.1 h₀ h₁).2.1
 have good(y:E)(hy:y∈K):0≤y 0 ∧ 0≤y 1 ∧ B y=y:=by
   obtain ⟨h₀,h₁⟩:=axis y hy
   exact ⟨ge_of_eq h₀,ge_of_eq h₁,(gnc_actual_four_quadrant_boost_is_same_linear_map a y).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a y h₀ h₁)⟩
 have inv(y:E)(hy:y∈K)(u v:Ix4):∀ᶠ z in 𝓝 y,0<z 0→0<z 1→
   A.G z u v=actualFaceBoostScalar a u*actualFaceBoostScalar a v*A.G (B z) u v ∧
   A.F z u v=actualFaceBoostScalar a u*actualFaceBoostScalar a v*A.F (B z) u v:=by
   have yv:y∈V:=⟨sub hy,show B y∈A.O by rw [(good y hy).2.2];exact sub hy⟩
   filter_upwards [vo.mem_nhds yv] with z zv
   intro ha hb
   have ct(p:E)(hp:p∈A.O)(j k:Ix4):=
     And.intro (((A.differentiable j k).1.contDiffAt (A.O.isOpen.mem_nhds hp)).continuousAt)
       (((A.differentiable j k).2.contDiffAt (A.O.isOpen.mem_nhds hp)).continuousAt)
   have pr:=the_same_true_stationary_quadrant_identification_transports_both_completed_physical_tensors_to_the_entire_closed_corner_without_placing_its_origin_in_M
     H t₀ V vo X X B A.G A.F A.G A.F left step raw (fun _ _=>B.contDiff.contDiffAt)
     z zv ha.le hb.le (ct _ zv.2) (ct _ zv.1) (eAxis u) (eAxis v)
   have tensorRow(g:Cov2)(h:immersionMetric g B z (eAxis u) (eAxis v)=chartB g z (eAxis u) (eAxis v)):
      g z u v=actualFaceBoostScalar a u*actualFaceBoostScalar a v*g (B z) u v:=by
     change chartB g (B z) (fderiv ℝ B z (eAxis u)) (fderiv ℝ B z (eAxis v))=_ at h
     rw [B.fderiv,scaleColumns,scaleColumns] at h
     simp only [map_smul,_root_.smul_apply,smul_eq_mul,chartB_axes] at h
     rw [←h];ring
   exact ⟨tensorRow _ pr.1,tensorRow _ pr.2⟩
 obtain ⟨d,dp,dsub⟩:=kc.exists_cthickening_subset_open A.O.isOpen sub
 let h:=eAxis 0+eAxis 1
 let w:=d/(‖h‖+1)
 have den:0<‖h‖+1:=by positivity
 have wp:0<w:=div_pos dp den
 have stay(y:E)(hy:y∈K)(t:ℝ)(ht:t∈Icc 0 w):y+t • h∈A.O:=by
   apply dsub
   apply Metric.mem_cthickening_of_dist_le (y+t • h) y d K hy
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
   calc t*‖h‖≤t*(‖h‖+1):=mul_le_mul_of_nonneg_left (by linarith) ht.1
        _≤d:=(le_div_iff₀ den).mp ht.2
 refine ⟨w,wp,stay,?_,?_⟩
 · intro I u v
   exact the_material_one_sided_stationary_law_itself_pays_the_sharp_quadratic_and_linear_estimates_after_every_native_coframe_word_up_to_a_missing_original_origin κ a gt A.O K kc w wp A.G
     (fun j k=>(A.differentiable j k).1) good stay (fun y hy j k=>(inv y hy j k).mono (fun z hz ha hb=>(hz ha hb).1)) I u v
 · intro I u v
   exact the_material_one_sided_stationary_law_itself_pays_the_sharp_quadratic_and_linear_estimates_after_every_native_coframe_word_up_to_a_missing_original_origin κ a gt A.O K kc w wp A.F
     (fun j k=>(A.differentiable j k).2) good stay (fun y hy j k=>(inv y hy j k).mono (fun z hz ha hb=>(hz ha hb).2)) I u v
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_named_Gaussian_arm_and_its_genuine_exterior_stationary_step_pay_all_diagonal_words_of_both_original_fields_on_one_common_positive_strip
