import C30RSeatEndsTheTrueSpacelikeDiagonalOfTheSameSmoothNondegenerateTwoAxisMetricHasABoundedPhysicalMeanCurvatureAllTheWayToItsAngularZeroSectionR3
import C30RSeatEndsEachPositiveGravityOrdinaryEndOfTheUnchangedPhysicalCountedRosterHasAnActuallyTotallyGeodesicAngularZeroSectionForItsOwnTwoAxisMetric
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
local notation "E" => SpaceTimeModel

/-- The virtual and genuine bifurcation charts use the same positive
pairing of their two null coordinate axes.  No choice of an inverse
Lorentz frame survives this identity. -/
theorem the_same_actual_two_null_axis_rows_make_the_genuine_balanced_diagonal_covector_strictly_timelike
 (G:Cov2)(x:E)(m:ℝ)(p:0<m)(det:(G x).det≠0)
 (a:∀k:Ix4,G x 0 k=if k=1 then m else 0)(b:∀k:Ix4,G x 1 k=if k=0 then m else 0):
 originalDiagonalInverseSquare G x= -2/m ∧ originalDiagonalInverseSquare G x<0:=by
 have eqv(i k:Ix4):∑j:Ix4,G x i j*(G x)⁻¹ j k=(1:Matrix Ix4 Ix4 ℝ) i k:=
  congrArg (fun v:Matrix Ix4 Ix4 ℝ=>v i k) (Matrix.mul_nonsing_inv (G x) (isUnit_iff_ne_zero.mpr det))
 have rowB (k:Ix4):m*(G x)⁻¹ 1 k=(if (0:Ix4)=k then 1 else 0):=by
  simpa only [a,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.one_apply] using eqv 0 k
 have rowA (k:Ix4):m*(G x)⁻¹ 0 k=(if (1:Ix4)=k then 1 else 0):=by
  simpa only [b,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.one_apply] using eqv 1 k
 have s0:=rowB 0;have s1:=rowB 1;have t0:=rowA 0;have t1:=rowA 1
 simp only [if_pos rfl,if_neg (by decide : (0:Ix4)≠1),if_neg (by decide : (1:Ix4)≠0)] at s0 s1 t0 t1
 simp only [ite_true] at s0 t1
 have q:originalDiagonalInverseSquare G x= -2/m:=by
  dsimp only [originalDiagonalInverseSquare,originalDiagonalSharp]
  apply (eq_div_iff p.ne').2;nlinarith only [s0,s1,t0,t1]
 exact ⟨q,q.trans_lt (div_neg_of_neg_of_pos (by norm_num) p)⟩

theorem a_normalized_positive_gravity_ordinary_room_has_a_timelike_geometric_diagonal_at_its_true_angular_zero_section
 (G:Cov2)(O:Set E)(x:E)(xb:x 1=0)(det:(G x).det≠0)(κ T:ℝ)(ng:ActualRegisteredNormalFormOfTheCompletedArm κ T G O):
 originalDiagonalInverseSquare G x= -4 ∧ originalDiagonalInverseSquare G x<0:=by
 obtain ⟨f,h,γ,read,_,_,_⟩:=ng
 have a(k:Ix4):G x 0 k=if k=1 then (1:ℝ)/2 else 0:=by
  have b:axisRead 1 x=0:=xb
  rw [read];fin_cases k <;>simp [gncActualCompletedMetricMatrix,gncActualCompletedMetricValue,gncActualCornerReadVelocity,gncQuadrantMetricValue,eAxis,b]
 have b(k:Ix4):G x 1 k=if k=0 then (1:ℝ)/2 else 0:=by
  rw [read];exact (gnc_actual_corner_metric_B_row_is_constant κ T f h γ x k).1
 obtain ⟨eqv,neg⟩:=the_same_actual_two_null_axis_rows_make_the_genuine_balanced_diagonal_covector_strictly_timelike G x ((1:ℝ)/2) (by norm_num) det a b
 exact ⟨by rw [eqv];norm_num,neg⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_two_null_axis_rows_make_the_genuine_balanced_diagonal_covector_strictly_timelike
#print axioms EMClassification.C30RSeatEnds.a_normalized_positive_gravity_ordinary_room_has_a_timelike_geometric_diagonal_at_its_true_angular_zero_section
