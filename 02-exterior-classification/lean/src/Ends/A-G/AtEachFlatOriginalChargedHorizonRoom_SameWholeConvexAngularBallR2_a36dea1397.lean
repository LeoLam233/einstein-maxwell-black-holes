import C30RSeatEndsTheClosedPhysicalRotationFormAndTrueTwoAngularStructureEquationsMakeOneSmoothEuclideanWriterOfTheSameOriginalScreenMetricR2
import C30RSeatEndsTheCurvatureOfTheOriginalOrthonormalScreenConnectionIsItsActualAngularCurlSoFlatnessMakesTheNativeConnectionFormClosedR3
import C30RSeatEndsTheGenuineMetricGradientDensityOfAScalarOnThePhysicalAngularZeroSectionHasTheSameDivergenceAsItsLiteralFourDimensionalGaussianWriterR2
open Set Filter Function Matrix
open scoped ContDiff Topology Manifold BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "D" => originalNHNativeAngularDerivative
local notation "D₂" => nativePhysicalAngularPartial
theorem a_flat_actual_Einstein_Maxwell_screen_in_the_original_signed_Gaussian_room_has_a_smooth_Euclidean_writer_paying_its_own_physical_metric_on_every_pair_of_angular_vectors
 {U:Set E}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(pos:∀z∈U,0<A.a z)
 (B:Set Y)(bo:IsOpen B)(conv:Convex ℝ B)(inU:MapsTo chargedGaussianAngleInjection B U)
 (flat:∀y∈B,actualNHNativeScreenRicci A.a A.b A.c (chargedGaussianAngleInjection y) 0 0=0):
 ∃X:Y→Y,ContDiffOn ℝ ∞ X B ∧ ∀y∈B,∀u v:Y,
  let T:=fderiv ℝ X y
  (T u).1*(T v).1+(T u).2*(T v).2=chargedTrueScreenG A (chargedGaussianAngleInjection y) u v:=by
 let L:=chargedGaussianAngleInjection
 let e:=originalAngularOrthonormalCovectorZero A;let f:=originalAngularOrthonormalCovectorOne A;let om:=originalAngularOrthonormalConnection A
 let C:=fun (k i j:Fin 2)(z:E)=>actualNHScreenChristoffel A.a A.b A.c z k i j
 obtain ⟨reg,body⟩:=the_true_cholesky_rows_of_the_positive_original_horizon_screen_are_a_smooth_orthonormal_coframe_for_the_same_physical_metric A pos
 obtain ⟨os,rot⟩:=the_full_covariant_derivatives_of_both_real_orthonormal_rows_are_rotations_by_the_one_actual_physical_angular_connection A op pos
 have restr{g:E→ℝ}(s:ContDiffOn ℝ ∞ g U):ContDiffOn ℝ ∞ (g ∘ L) B:=s.comp L.contDiff.contDiffOn inU
 have part{g:E→ℝ}(s:ContDiffOn ℝ ∞ g U)(y:Y)(hy:y∈B)(k:Fin 2):D₂ k (g ∘ L) y=D k g (L y):=by
   have orig:=the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative g y ((s.contDiffAt (op.mem_nhds (inU hy))).differentiableAt (by simp)) k
   have basis:nativePhysicalAngularColumn k=trueChargedAngularBasis k:=by fin_cases k <;>rfl
   simpa only [nativePhysicalAngularPartial,basis] using orig
 have compatibility(y:Y)(hy:y∈B):
    (D₂ 0 (e 1 ∘ L) y-D₂ 1 (e 0 ∘ L) y= -(om 0 (L y))*f 1 (L y)+om 1 (L y)*f 0 (L y)) ∧
    (D₂ 0 (f 1 ∘ L) y-D₂ 1 (f 0 ∘ L) y=om 0 (L y)*e 1 (L y)-om 1 (L y)*e 0 (L y)):=by
   let x:=L y
   have h₀:C 0 0 1 x=C 0 1 0 x:=congrFun (the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A 0 0 1) x
   have h₁:C 1 0 1 x=C 1 1 0 x:=congrFun (the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A 1 0 1) x
   have rr(i j:Fin 2):(D i (e j) x-(C 0 i j x*e 0 x+C 1 i j x*e 1 x)= -om i x*f j x) ∧
       (D i (f j) x-(C 0 i j x*f 0 x+C 1 i j x*f 1 x)=om i x*e j x):=by
     simpa only [originalNHNativeCovectorDerivative,Fin.sum_univ_two] using rot x (inU hy) i j
   have c₀:=rr 0 1;have c₁:=rr 1 0;rw [h₀,h₁] at c₀
   rw [part (reg 1).1 y hy 0,part (reg 0).1 y hy 1,part (reg 1).2 y hy 0,part (reg 0).2 y hy 1]
   constructor
   · linear_combination c₀.1-c₁.1
   · linear_combination c₀.2-c₁.2
 obtain ⟨X,xs,read⟩:=the_closed_rotation_form_and_the_two_true_angular_structure_equations_integrate_to_one_smooth_Euclidean_writer_of_the_original_metric B bo conv (fun i=>e i ∘ L) (fun i=>f i ∘ L) (fun i=>om i ∘ L) (fun i=>restr (reg i).1) (fun i=>restr (reg i).2) (fun i=>restr (os i)) (fun y hy=>by rw [part (os 1) y hy 0,part (os 0) y hy 1];exact the_true_original_screen_has_closed_native_rotation_form_at_each_actual_flat_angular_point A op pos (L y) (inU hy) (flat y hy)) (fun y hy=>(compatibility y hy).1) (fun y hy=>(compatibility y hy).2)
 refine ⟨X,xs,?_⟩
 intro y hy u v
 have row:=read y hy u v
 let x:=L y
 have g(i j:Fin 2):e i x*e j x+f i x*f j x=actualNHScreenCov A.a A.b A.c x i j:=(body x (inU hy)).2.2.2 i j
 have g₀:e 0 x*e 0 x+f 0 x*f 0 x=A.a x:=g 0 0
 have g₁:e 0 x*e 1 x+f 0 x*f 1 x=A.b x:=g 0 1
 have g₂:e 1 x*e 1 x+f 1 x*f 1 x=A.c x:=g 1 1
 refine row.trans ?_
 change (e 0 x*u.1+e 1 x*u.2)*(e 0 x*v.1+e 1 x*v.2)+(f 0 x*u.1+f 1 x*u.2)*(f 0 x*v.1+f 1 x*v.2)=A.a x*u.1*v.1+A.b x*(u.1*v.2+u.2*v.1)+A.c x*u.2*v.2
 linear_combination (u.1*v.1)*g₀+(u.1*v.2+u.2*v.1)*g₁+(u.2*v.2)*g₂
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_flat_actual_Einstein_Maxwell_screen_in_the_original_signed_Gaussian_room_has_a_smooth_Euclidean_writer_paying_its_own_physical_metric_on_every_pair_of_angular_vectors
