import C30RTod5TheOriginalHarmonicLogReceivingChartPaysTheActualSpatialProjectionAndFirstDerivativeInTheSameCartesianAxes

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "V" => SpaceModel

private def c30rTod5RealCartesianLogRadius (x:V):V :=
  Real.log (x 0) • endUnitAxis 0+x 1 • endUnitAxis 1+x 2 • endUnitAxis 2

private def c30rTod5RealCartesianExpRadius (x:V):V :=
  Real.exp (x 0) • endUnitAxis 0+x 1 • endUnitAxis 1+x 2 • endUnitAxis 2

/-- A genuine spatial chart, not a formal change in a tensor estimate:
its inverse exponentiates only the true positive ratio coordinate,
and the chosen original Cartesian centre and scale are unchanged. -/
theorem c30rTod5_the_literal_far_logarithmic_reception_is_a_true_open_spatial_rechart_with_its_smooth_inverse
    (q:V)(ε:ℝ)(εp:0<ε):
    ∃A:OpenPartialHomeomorph V V,
      A.source={x|0<x 0} ∧ A.target=univ ∧
      (∀x,A x=q+ε • c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,x))) ∧
      (∀y,A.symm y=c30rTod5RealCartesianExpRadius (ε⁻¹ • (y-q))) ∧
      ContDiffOn ℝ ∞ A A.source ∧ ContDiff ℝ ∞ A.symm :=by
  let U:Set V:={x|0<x 0}
  let L:=c30rTod5RealCartesianLogRadius
  let E:=c30rTod5RealCartesianExpRadius
  let R:=fun x:V=>q+ε • L x
  let S:=fun y:V=>E (ε⁻¹ • (y-q))
  let T:=fun x:V=>actualAxisRepack.symm ((0:ℝ),x)
  have sT:ContDiff ℝ ∞ T:=actualAxisRepack.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have col(i:Ix3):ContDiff ℝ ∞ (fun x:V=>x i):=(axisRead i.succ).contDiff.comp sT
  have Uo:IsOpen U:=isOpen_Ioi.preimage (col 0).continuous
  have l(t:V)(Z:t∈U):ContDiffAt ℝ ∞ (fun x:V=>Real.log (x 0)) t:=by
    have lb:ContDiffAt ℝ ∞ Real.log (t 0):=Real.contDiffAt_log.mpr (show 0<t 0 from Z).ne'
    exact lb.comp t (col 0).contDiffAt
  have ls:ContDiffOn ℝ ∞ (fun x:V=>Real.log (x 0)) U:=fun t Z=>(l t Z).contDiffWithinAt
  have Ls:ContDiffOn ℝ ∞ L U:=
    ((ls.smul contDiffOn_const).add
      ((col 1).contDiffOn.smul contDiffOn_const)).add ((col 2).contDiffOn.smul contDiffOn_const)
  have Es:ContDiff ℝ ∞ E:=
    (((Real.contDiff_exp.comp (col 0)).smul contDiff_const).add
      ((col 1).smul contDiff_const)).add ((col 2).smul contDiff_const)
  have Rs:ContDiffOn ℝ ∞ R U:=contDiffOn_const.add (Ls.const_smul ε)
  have Ss:ContDiff ℝ ∞ S:=Es.comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)
  have inside(x:V):E x∈U:=by
    change (0:ℝ)<E x 0
    simpa [E,c30rTod5RealCartesianExpRadius,endUnitAxis] using Real.exp_pos (x 0)
  have LE(x:V):L (E x)=x:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [L,E,c30rTod5RealCartesianExpRadius,c30rTod5RealCartesianLogRadius,endUnitAxis,Real.log_exp]
  have EL(x:V)(hx:x∈U):E (L x)=x:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [L,E,c30rTod5RealCartesianExpRadius,c30rTod5RealCartesianLogRadius,
      endUnitAxis,Real.exp_log (show 0<x 0 from hx)]
  have left(x:V)(hx:x∈U):S (R x)=x:=by
    change E (ε⁻¹ • (q+ε • L x-q))=x
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ εp.ne',one_smul,EL x hx]
  have right(y:V):R (S y)=y:=by
    change q+ε • L (E (ε⁻¹ • (y-q)))=y
    rw [LE,smul_smul,mul_inv_cancel₀ εp.ne',one_smul]
    abel
  let A:OpenPartialHomeomorph V V:=
    { toPartialEquiv:=
        { toFun:=R, invFun:=S,source:=U,target:=univ,map_source':=fun _ _=>mem_univ _,
          map_target':=fun x _=>inside (ε⁻¹ • (x-q)),left_inv':=left,right_inv':=fun x _=>right x }
      open_source:=Uo, open_target:=isOpen_univ, continuousOn_toFun:=Rs.continuousOn,
      continuousOn_invFun:=Ss.continuous.continuousOn }
  exact ⟨A,rfl,rfl,fun _=>rfl,fun _=>rfl,Rs,Ss⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_far_logarithmic_reception_is_a_true_open_spatial_rechart_with_its_smooth_inverse
