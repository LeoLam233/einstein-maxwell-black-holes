import C30RTod5TheOriginalHarmonicLogReceivingChartPaysTheActualSpatialProjectionAndFirstDerivativeInTheSameCartesianAxes
import C30RTod5TheOriginalTransportedUnitNormalOfTheSameFiniteRegraphPaysItsTrueRegularPressureWithoutAnIndependentNormalFieldR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

/-- At the center of its own logarithmic ratio room, the same
rescaled height's first jet is exactly the genuine physical
Cartesian first jet. The radial slope has no extra factor of
the outer radius or the stationary time normalization. -/
theorem c30rTod5_the_same_old_harmonic_height_recovers_its_exact_unscaled_cartesian_slope_at_the_true_logarithmic_wall_center
    (v:V→ℝ)(q:V)(ε:ℝ)(ep:0<ε)(vs:DifferentiableAt ℝ v q):
    let x:=endUnitAxis (0:Ix3)
    let s:=fun y:V=>actualAxisRepack.symm (0,y)
    let b:=fun y:V=>q+ε • c30rTod5HarmonicLogSpatialReceiver (s y)
    let h:=fun y:V=>ε⁻¹*v (b y)
    b x=q ∧ fderiv ℝ h x=fderiv ℝ v q ∧
      (actualGraphVerticalPhysicalSlope h (actualGraphTiltedRepackImmersion h x))=
        actualGraphVerticalPhysicalSlope v (actualGraphTiltedRepackImmersion v q):=by
  intro x s b h
  let z:=s x
  have rz:axisRead 1 z=1:=by change endUnitAxis (0:Ix3) 0=1; simp [endUnitAxis]
  have x₂:axisRead 2 z=0:=by change endUnitAxis (0:Ix3) 1=0; simp [endUnitAxis]
  have x₃:axisRead 3 z=0:=by change endUnitAxis (0:Ix3) 2=0; simp [endUnitAxis]
  have ζ0:c30rTod5HarmonicLogSpatialReceiver z=0:=by
    simp [c30rTod5HarmonicLogSpatialReceiver,rz,x₂,x₃]
  have bx:b x=q:=by change q+ε • c30rTod5HarmonicLogSpatialReceiver z=q;rw [ζ0,smul_zero,add_zero]
  let SL:=actualAxisRepack.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ V)
  have DS:HasFDerivAt s SL x:=SL.hasFDerivAt
  have ds(i:Ix3):SL (endUnitAxis i)=eAxis i.succ:=by
    apply actualAxisRepack.injective
    change actualAxisRepack (actualAxisRepack.symm (0,endUnitAxis i))=_
    rw [actualAxisRepack.apply_symm_apply]
    apply Prod.ext
    · change 0=eAxis i.succ 0
      simp [eAxis,Ne.symm (Fin.succ_ne_zero i)]
    · apply PiLp.ext
      intro j
      change endUnitAxis i j=eAxis i.succ j.succ
      simp [endUnitAxis,eAxis,eq_comm]
  have dζ:=c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape z (by rw [rz];norm_num)
  let A:= (c30rTod5HarmonicLogSpatialJacobian z).comp SL
  have CA(i:Ix3):A (endUnitAxis i)=endUnitAxis i:=by
    change c30rTod5HarmonicLogSpatialJacobian z (SL (endUnitAxis i))=_
    rw [ds,dζ.2.2.2.2 i]
    simp [c30rTod5HarmonicLogSpatialLeg,rz]
  have IA:A=ContinuousLinearMap.id ℝ V:=by
    apply ContinuousLinearMap.ext
    intro y
    change A y=y
    calc
      _=A (∑i:Ix3,y i • endUnitAxis i):=congrArg A (sum_smul_endUnitAxis y).symm
      _=∑i:Ix3,y i • endUnitAxis i:=by simp only [map_sum,map_smul,CA]
      _=y:=sum_smul_endUnitAxis y
  have dB:HasFDerivAt b (ε • ContinuousLinearMap.id ℝ V) x:=by
    have D':HasFDerivAt (c30rTod5HarmonicLogSpatialReceiver∘s) A x:=dζ.2.2.1.comp x DS
    change HasFDerivAt (fun y:V=>q+ε • (c30rTod5HarmonicLogSpatialReceiver∘s) y) _ x
    rw [←IA]
    exact (D'.const_smul ε).const_add q
  have dh:HasFDerivAt h (ε⁻¹ • ((fderiv ℝ v q).comp (ε • ContinuousLinearMap.id ℝ V))) x:=by
    have D':HasFDerivAt v (fderiv ℝ v q) (b x):=bx.symm ▸ vs.hasFDerivAt
    exact (D'.comp x dB).const_mul ε⁻¹
  have rh:fderiv ℝ h x=fderiv ℝ v q:=by
    rw [dh.fderiv]
    ext y
    simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_smul,
      inv_mul_cancel₀ ep.ne',one_smul]
  refine ⟨bx,rh,?_⟩
  funext i
  change (actualGraphFullJetDisplay h (actualAxisRepack (actualAxisRepack.symm (h x,x))).2).2.2.ofLp i=
    (actualGraphFullJetDisplay v (actualAxisRepack (actualAxisRepack.symm (v q,q))).2).2.2.ofLp i
  simp only [actualAxisRepack.apply_symm_apply]
  exact (actualGraph_same_regraph_actual_slope_in_Appendix_axis h x i).trans
    ((congrArg (fun L:V→L[ℝ]ℝ=>L (endUnitAxis i)) rh).trans
      (actualGraph_same_regraph_actual_slope_in_Appendix_axis v q i).symm)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_old_harmonic_height_recovers_its_exact_unscaled_cartesian_slope_at_the_true_logarithmic_wall_center

