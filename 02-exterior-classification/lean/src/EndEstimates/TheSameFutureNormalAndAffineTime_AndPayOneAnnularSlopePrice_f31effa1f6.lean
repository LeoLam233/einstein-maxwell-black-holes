import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open scoped BigOperators Topology Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
private def toMeasuredCenterUnit (r:ℝ)(i:Ix4):ℝ:=if i=0 then r⁻¹ else 1
private def fromMeasuredCenterUnit (r:ℝ)(i:Ix4):ℝ:=if i=0 then r else 1

private theorem tod6_recenter_one_actual_inverse
 (r:ℝ)(rp:0<r)(A B:Matrix Ix4 Ix4 ℝ)(det:IsUnit A.det)
 (eq:∀i k,B i k=toMeasuredCenterUnit r i*A i k*toMeasuredCenterUnit r k):
 IsUnit B.det ∧ ∀i k,B⁻¹ i k=fromMeasuredCenterUnit r i*A⁻¹ i k*fromMeasuredCenterUnit r k:=by
 classical
 let D:=Matrix.diagonal (toMeasuredCenterUnit r)
 let F:=Matrix.diagonal (fromMeasuredCenterUnit r)
 have iso:D*F=1:=by
   rw [Matrix.diagonal_mul_diagonal]
   have coeff:(toMeasuredCenterUnit r)*(fromMeasuredCenterUnit r)=1:=by
     funext i;by_cases h:i=0 <;> simp [toMeasuredCenterUnit,fromMeasuredCenterUnit,h,rp.ne']
   change Matrix.diagonal ((toMeasuredCenterUnit r)*(fromMeasuredCenterUnit r))=1
   rw [coeff] <;> rfl 
 have Bval:B=D*A*D:=by ext i k;rw [Matrix.mul_diagonal,Matrix.diagonal_mul,eq]
 have good:B*(F*A⁻¹*F)=1:=by
   rw [Bval]
   calc (D*A*D)*(F*A⁻¹*F)=D*(A*(D*F)*A⁻¹)*F:=by simp only [Matrix.mul_assoc]
        _=1:=by rw [iso,Matrix.mul_one,Matrix.mul_nonsing_inv A det,Matrix.mul_one,iso]
 have detB:IsUnit B.det:=by
   apply isUnit_iff_ne_zero.mpr;intro bad
   have v:=congrArg Matrix.det good
   rw [Matrix.det_mul,bad,zero_mul,Matrix.det_one] at v;exact zero_ne_one v
 have inv:B⁻¹=F*A⁻¹*F:=Matrix.inv_eq_right_inv good
 refine ⟨detB,?_⟩;intro i k
 rw [inv,Matrix.mul_diagonal,Matrix.diagonal_mul]

private theorem tod6_actual_affine_observer_angle_is_its_normal_clock_component
 (G:Cov2)(z n:E)(det:IsUnit (G z).det):
 -chartB G z n (graphActualTemporalObserver G (axisRead 0) z)=
 (graphActualClockSquare G (axisRead 0) z)^(-(1/2):ℝ)*n 0:=by
 rw [graphActualTemporalObserver,map_smul,smul_eq_mul,actualGraph_clockGradient_written G (axisRead 0) z det n,(axisRead 0).fderiv,show axisRead 0 n=n 0 from rfl];ring

/-- At the same genuine event, as the radial blowup is recentered at a positive
interior radius r, its actual written first derivative scales by r. Its positive
pressure scales by r², the time component of its *same* unit normal by r,
and its fully normalized future angle relative to the genuine d-time clock is
invariant. It is the center estimate which then holds on a buffered annulus. -/
theorem c30rTod6_recentring_an_interior_point_at_its_true_radial_scale_and_angular_foot_preserves_the_entire_measured_time_angle_of_its_own_geometric_maximal_graph
 (r:ℝ)(rp:0<r)(G H:Cov2)(z w:E)(p q:GraphSlopeField)(det:IsUnit (G z).det)
 (gauge:∀i k,H w i k=(if i=0 then r⁻¹ else 1)*G z i k*(if k=0 then r⁻¹ else 1))
 (differential:∀i:Ix3,q w i=r*p z i)(positive:0<stationaryGraphPressure G p z)
 (clock:0<graphActualClockSquare G (axisRead 0) z):
 stationaryGraphPressure H q w=r^2*stationaryGraphPressure G p z ∧
 stationaryGraphNormalCoord H q w 0=r*stationaryGraphNormalCoord G p z 0 ∧
 graphActualClockSquare H (axisRead 0) w=r^2*graphActualClockSquare G (axisRead 0) z ∧
 -chartB H w (stationaryGraphNormalCoord H q w) (graphActualTemporalObserver H (axisRead 0) w)=
 -chartB G z (stationaryGraphNormalCoord G p z) (graphActualTemporalObserver G (axisRead 0) z):=by
 obtain ⟨di,includes⟩:=tod6_recenter_one_actual_inverse r rp (G z) (H w) det gauge
 have i00:((H w)⁻¹) 0 0=r^2*((G z)⁻¹) 0 0:=by rw [includes];simp [fromMeasuredCenterUnit];ring
 have i0(j:Ix3):((H w)⁻¹) 0 j.succ=r*((G z)⁻¹) 0 j.succ:=by rw [includes];simp [fromMeasuredCenterUnit]
 have ij(i j:Ix3):((H w)⁻¹) i.succ j.succ=((G z)⁻¹) i.succ j.succ:=by rw [includes];simp [fromMeasuredCenterUnit]
 have mixed:(∑i:Ix3,((H w)⁻¹) 0 i.succ*q w i)=r^2*(∑i:Ix3,((G z)⁻¹) 0 i.succ*p z i):=by
   rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;rw [i0,differential];ring
 have spatial:(∑i:Ix3,∑j:Ix3,((H w)⁻¹) i.succ j.succ*q w i*q w j)=r^2*(∑i:Ix3,∑j:Ix3,((G z)⁻¹) i.succ j.succ*p z i*p z j):=by
   rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;rw [ij,differential,differential];ring
 have pr:stationaryGraphPressure H q w=r^2*stationaryGraphPressure G p z:=by
   change (0-((H w)⁻¹) 0 0+2*(∑i:Ix3,((H w)⁻¹) 0 i.succ*q w i)-(∑i:Ix3,∑j:Ix3,((H w)⁻¹) i.succ j.succ*q w i*q w j))=r^2*(0-((G z)⁻¹) 0 0+2*(∑i:Ix3,((G z)⁻¹) 0 i.succ*p z i)-(∑i:Ix3,∑j:Ix3,((G z)⁻¹) i.succ j.succ*p z i*p z j))
   rw [i00,mixed,spatial];ring
 have n0:stationaryGraphNormalCoord H q w 0=r*stationaryGraphNormalCoord G p z 0:=by
   change ((∑i:Ix3,((H w)⁻¹) 0 i.succ*q w i)-((H w)⁻¹) 0 0)/Real.sqrt (stationaryGraphPressure H q w)=r*(((∑i:Ix3,((G z)⁻¹) 0 i.succ*p z i)-((G z)⁻¹) 0 0)/Real.sqrt (stationaryGraphPressure G p z))
   rw [mixed,i00,pr,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq rp.le]
   field_simp [rp.ne',(Real.sqrt_pos.mpr positive).ne'] <;> ring
 have sq:graphActualClockSquare H (axisRead 0) w=r^2*graphActualClockSquare G (axisRead 0) z:=by
   simp only [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric,i00];ring
 refine ⟨pr,n0,sq,?_⟩
 rw [tod6_actual_affine_observer_angle_is_its_normal_clock_component _ _ _ di,
     tod6_actual_affine_observer_angle_is_its_normal_clock_component _ _ _ det,sq,n0]
 let C:=graphActualClockSquare G (axisRead 0) z
 have pow(a:ℝ)(ap:0≤a):a^(-(1/2):ℝ)=(Real.sqrt a)⁻¹:=by rw [Real.rpow_neg ap,←Real.sqrt_eq_rpow]
 change (r^2*C)^(-(1/2):ℝ)*(r*_) = C^(-(1/2):ℝ)*_
 rw [pow (r^2*C) (mul_nonneg (sq_nonneg r) clock.le),pow C clock.le,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq rp.le]
 field_simp [rp.ne',(Real.sqrt_pos.mpr clock).ne']

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_recentring_an_interior_point_at_its_true_radial_scale_and_angular_foot_preserves_the_entire_measured_time_angle_of_its_own_geometric_maximal_graph
