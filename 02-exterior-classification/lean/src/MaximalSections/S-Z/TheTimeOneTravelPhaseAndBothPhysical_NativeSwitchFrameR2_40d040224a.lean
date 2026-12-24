import C30RTod5OneCompactTrueScaledEndModelPaysTheSamePhysicalAnnularClockThroughEveryOriginalCutoffR2
import C30RTod5TheActualThreeInstalledCapMetricsHaveTheSameLeadingNormalizedTimeRadiusAndScreenColumnsUsedForTheirPhysicalSwitchesR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)

def c30rTod5CanonicalTravelSlots : SpaceTimeModel≃L[ℝ]ℝ×ℝ×Ω :=
  (show SpaceTimeModel ≃ₗ[ℝ] ℝ×ℝ×Ω from
    { toFun:=fun w=>(w 0,w 1,w 2,w 3)
      invFun:=fun p=>WithLp.toLp 2 ![p.1,p.2.1,p.2.2.1,p.2.2.2]
      left_inv:=by intro w;apply PiLp.ext;intro i;fin_cases i <;> rfl
      right_inv:=by intro w;rfl
      map_add':=by intro w v;rfl
      map_smul':=by intro a w;rfl }).toContinuousLinearEquiv

private def c30rTod5CompensatedSlotEquiv (a b c:ℝ)(ha:a≠0)(hb:b≠0)(hc:c≠0)(Z:Ω):
    (ℝ×ℝ×Ω)≃L[ℝ]ℝ×ℝ×Ω :=
 (show (ℝ×ℝ×Ω)≃ₗ[ℝ]ℝ×ℝ×Ω from
   { toFun:=fun p=>(a*p.1,b*p.2.1,c • p.2.2-(a*p.1) • Z)
     invFun:=fun p=>(a⁻¹*p.1,b⁻¹*p.2.1,c⁻¹ • (p.2.2+p.1 • Z))
     left_inv:=by
       intro p
       refine Prod.ext ?_ (Prod.ext ?_ ?_)
       · change a⁻¹*(a*p.1)=_;rw [←mul_assoc,inv_mul_cancel₀ ha,one_mul]
       · change b⁻¹*(b*p.2.1)=_;rw [←mul_assoc,inv_mul_cancel₀ hb,one_mul]
       · change c⁻¹ • (c • p.2.2-(a*p.1) • Z+(a*p.1) • Z)=_
         rw [sub_add_cancel,smul_smul,inv_mul_cancel₀ hc,one_smul]
     right_inv:=by
       intro p
       refine Prod.ext ?_ (Prod.ext ?_ ?_)
       · change a*(a⁻¹*p.1)=_;rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul]
       · change b*(b⁻¹*p.2.1)=_;rw [←mul_assoc,mul_inv_cancel₀ hb,one_mul]
       · change c • (c⁻¹ • (p.2.2+p.1 • Z))-(a*(a⁻¹*p.1)) • Z=_
         rw [←mul_assoc a, mul_inv_cancel₀ ha,one_mul,smul_smul,mul_inv_cancel₀ hc,one_smul,add_sub_cancel_right]
     map_add':=by
       intro p q
       refine Prod.ext ?_ (Prod.ext ?_ ?_)
       · exact mul_add _ _ _
       · exact mul_add _ _ _
       · change c • (p.2.2+q.2.2)-(a*(p.1+q.1)) • Z=_
         rw [mul_add,add_smul,smul_add,add_sub_add_comm]
         rfl
     map_smul':=by
       intro u p
       refine Prod.ext ?_ (Prod.ext ?_ ?_)
       · change a*(u*p.1)=u*(a*p.1);ring
       · change b*(u*p.2.1)=u*(b*p.2.1);ring
       · change c • (u • p.2.2)-(a*(u*p.1)) • Z=u • (c • p.2.2-(a*p.1) • Z)
         rw [smul_sub,smul_smul,smul_smul,smul_smul,mul_left_comm a u,mul_comm c u] }).toContinuousLinearEquiv

/-- The input columns are the actual clock, signed radial direction, and
the two native screen directions. Compensation is by the installed model's
own tangential phase, with exactly the same physical time unit. -/
def c30rTod5PhysicalCapTravelFrame (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (a b c:ℝ)(ha:a≠0)(hb:b≠0)(hc:c≠0)(Z:Ω):SpaceTimeModel≃L[ℝ]SpaceTimeModel :=
  c30rTod5CanonicalTravelSlots.trans <|
    (c30rTod5CompensatedSlotEquiv a b c ha hb hc Z).trans
      (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L).trans actualAxisRepack.symm)

theorem c30rTod5_actual_physical_compensated_frame_reads_the_four_literal_native_columns
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(a b c:ℝ)(ha:a≠0)(hb:b≠0)(hc:c≠0)(Z:Ω)(v:SpaceTimeModel) :
    c30rTod5PhysicalCapTravelFrame L a b c ha hb hc Z v=
      actualAxisRepack.symm (a*v 0,L (b*v 1,c • (v 2,v 3)-(a*v 0) • Z)) := rfl

theorem c30rTod5_the_physical_travel_frame_supplies_invertibility_and_no_spatial_input_in_the_original_time_row
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(a b c:ℝ)(ha:a≠0)(hb:b≠0)(hc:c≠0)(Z:Ω) :
    let E:=c30rTod5PhysicalCapTravelFrame L a b c ha hb hc Z
    let J:=actualChartJacobian E (0:SpaceTimeModel)
    IsUnit J.det ∧ J 0 0=a ∧ (∀j:Ix3,J 0 j.succ=0) ∧
    (∀ u v:SpaceTimeModel,∀G:Matrix Ix4 Ix4 ℝ,
      actualFillingPair4 (J.transpose*G*J) u v=actualFillingPair4 G (E u) (E v)) :=by
  intro E J
  have eq (i j:Ix4):J i j=E (eAxis j) i:=by
    change fderiv ℝ (fun z:SpaceTimeModel=>E z i) 0 (eAxis j)=_
    have h:=((axisRead i).hasFDerivAt.comp (0:SpaceTimeModel) E.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℝ (fun z:SpaceTimeModel=>E z i) 0=(axisRead i).comp E.toContinuousLinearMap at h
    rw [h]
    rfl
  have vu (v:SpaceTimeModel):actualFillingHeightMatrixApply J v=E v:=by
    apply PiLp.ext;intro i
    change (∑ j:Ix4,J i j*v j)=E v i
    let C:SpaceTimeModel→L[ℝ]ℝ:=(axisRead i).comp E.toContinuousLinearMap
    have w:=congrArg C (sum_smul_eAxis v)
    rw [map_sum] at w
    have row(j:Ix4):C (v j • eAxis j)=v j*(E (eAxis j)) i:=by
      rw [map_smul]
      rfl
    simp only [row] at w
    change (∑ j:Ix4,v j*(E (eAxis j)) i)=E v i at w
    rw [←w]
    apply Finset.sum_congr rfl
    intro j _
    rw [eq,mul_comm]
  refine ⟨actual_chartJacobian_unit_of_local_inverse E E.symm 0
      E.toContinuousLinearMap.differentiableAt E.symm.toContinuousLinearMap.differentiableAt
      (Filter.Eventually.of_forall E.symm_apply_apply),?_,?_,?_⟩
  · rw [eq]
    change a*(eAxis 0) 0=a
    simp [eAxis]
  · intro j;rw [eq]
    change a*(eAxis j.succ) 0=0
    simp [eAxis,(Fin.succ_ne_zero j).symm]
  · intro u v G
    rw [actualFilling_matrix_pair_same_congruence,vu u,vu v]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_physical_travel_frame_supplies_invertibility_and_no_spatial_input_in_the_original_time_row
