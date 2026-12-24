import C30RTod5TheSamePhysicalBoostPaysItsNondegenerateNormalAndScreenQuadraticErrorsR2
import TOD2_CORNER_GNC_ACTUAL_FOUR_BOOST_TRUE_LINEAR_R2
open Set Filter Function TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 WedgeEdge Tod3.ChartCovariance
noncomputable section
local notation "E" => SpaceTimeModel

/-- The vector columns of ∂t, ρ∂ρ, ∂y¹ and ∂y² on the two-normal room;
these are smooth on BOTH axes. -/
def originalMixedPhysicalDifferentiationLeg (κ:ℝ)(i:Ix4)(x:E):E:=
 if i=0 then κ • ((axisRead 0 x) • eAxis 0-(axisRead 1 x) • eAxis 1) else
 if i=1 then (axisRead 0 x) • eAxis 0+(axisRead 1 x) • eAxis 1 else eAxis i

/-- m is the sum of the two normal weights of the covariant slots.  Its
zero-order term differentiates the two factors exp(m κ t) in the actual
time/radius/angle coframe rather than treating the basis as constant. -/
def originalMixedPhysicalCoframeWord (κ m:ℝ) : List Ix4→(E→ℝ)→E→ℝ
 | [],f=>f
 | i::I,f=>fun x=>fderiv ℝ (originalMixedPhysicalCoframeWord κ m I f) x
   (originalMixedPhysicalDifferentiationLeg κ i x)+(if i=0 then κ*m else 0)*originalMixedPhysicalCoframeWord κ m I f x

private theorem legsSmooth(κ:ℝ)(i:Ix4):ContDiff ℝ ∞ (originalMixedPhysicalDifferentiationLeg κ i):=by
 by_cases e:i=0
 · simp only [originalMixedPhysicalDifferentiationLeg,e,if_true]
   exact (((axisRead 0).contDiff.smul contDiff_const).sub ((axisRead 1).contDiff.smul contDiff_const)).const_smul κ
 · by_cases q:i=1
   · simp only [originalMixedPhysicalDifferentiationLeg,e,q,if_false,if_true]
     exact ((axisRead 0).contDiff.smul contDiff_const).add ((axisRead 1).contDiff.smul contDiff_const)
   · have h : originalMixedPhysicalDifferentiationLeg κ i=(fun _:E=>eAxis i):=funext (fun x=>by simp only [originalMixedPhysicalDifferentiationLeg,e,q,if_false])
     rw [h];exact contDiff_const

private theorem scaleColumns(a:ℝ)(i:Ix4):gncActualFourQuadrantBoostCL a (eAxis i)=actualFaceBoostScalar a i • eAxis i:=by
 have e:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a 0
 rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a 0).fderiv] at e
 fin_cases i
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.2

private theorem commuteLegs(κ a:ℝ)(i:Ix4)(x:E):
 gncActualFourQuadrantBoostCL a (originalMixedPhysicalDifferentiationLeg κ i x)=
 originalMixedPhysicalDifferentiationLeg κ i (gncActualFourQuadrantBoostCL a x):=by
 let P:=gncActualFourQuadrantBoostCL a
 obtain ⟨u,v,_,_⟩:=gnc_actual_four_quadrant_boost_reads_all_coordinates a x
 have h0:axisRead 0 (P x)=a*axisRead 0 x:=by rw [show P x=_ from gnc_actual_four_quadrant_boost_is_same_linear_map a x];exact u
 have h1:axisRead 1 (P x)=(axisRead 1 x)*a⁻¹:=by rw [show P x=_ from gnc_actual_four_quadrant_boost_is_same_linear_map a x, v,div_eq_mul_inv]
 change axisRead 0 (gncActualFourQuadrantBoostCL a x)=_ at h0
 change axisRead 1 (gncActualFourQuadrantBoostCL a x)=_ at h1
 change P (_)=_
 by_cases z:i=0
 · subst i;simp only [originalMixedPhysicalDifferentiationLeg,if_true,map_smul,map_sub,scaleColumns,h0,h1,smul_smul]
   norm_num [P,scaleColumns,actualFaceBoostScalar,actualFaceBoostExponent,smul_smul,h0,h1,mul_comm]
 · by_cases u:i=1
   · subst i;simp only [originalMixedPhysicalDifferentiationLeg,z,if_false,if_true,map_add,map_smul,scaleColumns,h0,h1,smul_smul]
     norm_num [P,scaleColumns,actualFaceBoostScalar,actualFaceBoostExponent,smul_smul,h0,h1,mul_comm]
   · simp only [originalMixedPhysicalDifferentiationLeg,z,u,if_false]
     simpa [P,actualFaceBoostScalar,actualFaceBoostExponent,z,u] using scaleColumns a i

private theorem realWordSmooth(κ m:ℝ)(O:Opens E)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f O)(I:List Ix4):
 ContDiffOn ℝ ∞ (originalMixedPhysicalCoframeWord κ m I f) O:=by
 induction I with
 | nil =>exact fs
 | cons i I ih =>exact ((ih.fderiv_of_isOpen O.isOpen (by simp)).clm_apply (legsSmooth κ i).contDiffOn).add (contDiffOn_const.mul ih)

private theorem realWordBoost(κ m c a:ℝ)(O:Opens E)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f O)(p:E)(hp:p∈O)
 (fix:gncActualFourQuadrantBoostCL a p=p)
 (inv:f=ᶠ[𝓝 p](fun x=>c*f (gncActualFourQuadrantBoostCL a x)))(I:List Ix4):
 (originalMixedPhysicalCoframeWord κ m I f)=ᶠ[𝓝 p](fun x=>c*originalMixedPhysicalCoframeWord κ m I f (gncActualFourQuadrantBoostCL a x)):=by
 let P:=gncActualFourQuadrantBoostCL a
 have po:P p∈O:=by change gncActualFourQuadrantBoostCL a p∈O;rw [fix];exact hp
 have inside:∀ᶠ x in 𝓝 p,P x∈O:=P.continuous.continuousAt.eventually (O.isOpen.mem_nhds po)
 induction I with
 | nil=>exact inv
 | cons i I ih=>
   let q:=originalMixedPhysicalCoframeWord κ m I f
   filter_upwards [ih.eventuallyEq_nhds,inside] with x germ hx
   have D:=((((realWordSmooth κ m O f fs I).contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x P.hasFDerivAt).const_mul c
   have g:q=ᶠ[𝓝 x](fun z=>c*q (P z)):=germ
   have value:q x=c*q (P x):=g.self_of_nhds
   have dr:fderiv ℝ q x (originalMixedPhysicalDifferentiationLeg κ i x)=c*fderiv ℝ q (P x) (originalMixedPhysicalDifferentiationLeg κ i (P x)):=by
     rw [g.fderiv_eq,show fderiv ℝ (fun z=>c*q (P z)) x=_ from D.fderiv,_root_.smul_apply,ContinuousLinearMap.comp_apply,commuteLegs,smul_eq_mul]
   change fderiv ℝ q x _+_*q x=c*(fderiv ℝ q (P x) _+_*q (P x))
   rw [dr,value];ring

/-- The sharp orders in C30R L2582--2586 survive every fixed word of
the three physical differential operators.  No all-order bound, nor a
normal one-jet of any differentiated coefficient, is requested. -/
theorem the_actual_two_null_stationary_return_pays_the_quadratic_pure_and_linear_mixed_errors_after_every_log_radial_stationary_or_angular_word_on_the_same_compact_piece
 (κ a:ℝ)(gt:1<a)(O:Opens E)(K:Set E)(kc:IsCompact K)(w:ℝ)(wp:0<w)(g:Cov2)
 (smooth:∀i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
 (fixed:∀y∈K,gncActualFourQuadrantBoostCL a y=y)
 (stay:∀y∈K,∀t∈Icc (0:ℝ) w,y+t • (eAxis 0+eAxis 1)∈O)
 (inv:∀y∈K,∀i j,(fun x=>g x i j)=ᶠ[𝓝 y](fun x=>actualFaceBoostScalar a i*actualFaceBoostScalar a j*g (gncActualFourQuadrantBoostCL a x) i j))
 (I:List Ix4)(i j:Ix4):
 let m:ℝ:=((actualFaceBoostExponent i+actualFaceBoostExponent j:ℤ):ℝ)
 let u:=originalMixedPhysicalCoframeWord κ m I (fun x=>g x i j)
 ∃C≥0,∀y∈K,∀t∈Icc (0:ℝ) w,let z:=y+t • (eAxis 0+eAxis 1)
 (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j=1→|u z-u y|≤C*t^2) ∧
 (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j≠1→|u z|≤C*t):=by
 intro m u
 let G:Cov2:=fun x b k=>originalMixedPhysicalCoframeWord κ m I (fun z=>g z b k) x
 have hb(y:E)(hy:y∈K):y∈O:=by simpa only [zero_smul,add_zero] using stay y hy 0 ⟨le_rfl,wp.le⟩
 have sym(y:E)(hy:y∈K)(b k:Ix4):(fun x=>G x b k)=ᶠ[𝓝 y](fun x=>actualFaceBoostScalar a b*actualFaceBoostScalar a k*G (gncActualFourQuadrantBoostCL a x) b k):=
   realWordBoost κ m _ a O _ (smooth b k) y (hb y hy) (fixed y hy) (inv y hy b k) I
 have zero(y:E)(hy:y∈K)(b k:Ix4)(odd:actualGraphFaceMetricSign b*actualGraphFaceMetricSign k≠1):G y b k=0:=by
   have val:=(sym y hy b k).self_of_nhds
   change G y b k=actualFaceBoostScalar a b*actualFaceBoostScalar a k*G (gncActualFourQuadrantBoostCL a y) b k at val
   rw [fixed y hy] at val
   have own:G y b k=([b,k].map (actualFaceBoostScalar a)).prod*G y b k:=by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using val
   have parity:=actualFace_boost_invariant_coefficient_even a (G y b k) gt [b,k] own
   simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at parity
   exact (mul_eq_zero.mp (show (actualGraphFaceMetricSign b*actualGraphFaceMetricSign k-1)*G y b k=0 by linear_combination -parity)).resolve_left (sub_ne_zero.mpr odd)
 obtain ⟨C,Cp,R⟩:=c30rTod5_the_same_original_positive_boost_and_two_null_axes_give_the_balanced_metric_normal_quadratic_mixed_linear_and_radial_derivative_prices eAxis a gt (gncActualFourQuadrantBoostCL a) (scaleColumns a) O K kc w wp G (fun b k=>realWordSmooth κ m O _ (smooth b k) I) fixed sym stay zero i j
 exact ⟨C,Cp,fun y hy t ht=>⟨fun same=>((R y hy t ht).2.1 same).1,fun different=>((R y hy t ht).2.2 different).1⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_two_null_stationary_return_pays_the_quadratic_pure_and_linear_mixed_errors_after_every_log_radial_stationary_or_angular_word_on_the_same_compact_piece
