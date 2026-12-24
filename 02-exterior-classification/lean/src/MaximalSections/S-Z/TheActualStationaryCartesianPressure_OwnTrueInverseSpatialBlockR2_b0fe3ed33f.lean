import TOD4_GRAPH_ACTUAL_OUTER_ZERO_SECTION_REAL_SHIFT_FORCE_R3
import TOD4_MAXIMAL_GRAPH_SYMBOL_R8

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel

/-- The actual stationary Cartesian symbol sees the same
nonlinear pressure and a nonnegative rank-one addition.
Its lower ellipticity needs only the actual inverse spatial block
and the upper bound for pressure, with no Hessian input. -/
theorem c30rTod5_the_real_stationary_pressure_jet_pays_its_own_full_slope_symbol_with_the_lorentz_rank_one_term
    (G:Cov2)(x p v:V):
    let z:=actualGraphOuterZeroWrittenPoint x
    let q:=(G z)⁻¹
    let P:=stationaryGraphPressure G (fun _ i=>p i) z
    let m:=chartVolumeDensity G z
    let c:=∑i:Ix3,((∑j:Ix3,q i.succ j.succ*p j)-q i.succ 0)*v i
    let n:=∑i:Ix3,(∑j:Ix3,q i.succ j.succ*v j)*v i
    q.transpose=q→0<P→
    (∀i,DifferentiableAt ℝ (actualGraphOuterSameStationaryFlux G i) (x,p))→
    (∑i:Ix3,(∑j:Ix3,fderiv ℝ (actualGraphOuterSameStationaryFlux G i) (x,p)
      (0,endUnitAxis j)*v j)*v i)=m/Real.sqrt P*(n+c^2/P):=by
  intro z q P m c n sym Pp D
  have qs(i j:Ix4):q i j=q j i:=(congrArg (fun d:Matrix Ix4 Ix4 ℝ=>d i j) sym).symm
  have s10:q 1 0=q 0 1:=qs 1 0
  have s20:q 2 0=q 0 2:=qs 2 0
  have s30:q 3 0=q 0 3:=qs 3 0
  have s21:q 2 1=q 1 2:=qs 2 1
  have s31:q 3 1=q 1 3:=qs 3 1
  have s32:q 3 2=q 2 3:=qs 3 2
  have i0:(0:Ix3).succ=(1:Ix4):=rfl
  have i1:(1:Ix3).succ=(2:Ix4):=rfl
  have i2:(2:Ix3).succ=(3:Ix4):=rfl
  have pressure(t:ℝ):stationaryGraphPressure G (fun _ i=>(p+t • v) i) z=P-(2*c)*t-n*t^2:=by
    unfold P c n stationaryGraphPressure
    change _ = _
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Fin.sum_univ_three,i0,i1,i2,
      show (G z)⁻¹=q from rfl,s10,s20,s30,s21,s31,s32]
    ring
  have value(t:ℝ):
      (∑i:Ix3,actualGraphOuterSameStationaryFlux G i (x,p+t • v)*v i)=graphFluxRay m P c n t:=by
    change (∑i:Ix3,m*(((∑j:Ix3,q i.succ j.succ*(p+t • v) j)-q i.succ 0)/
      Real.sqrt (stationaryGraphPressure G (fun _ j=>(p+t • v) j) z))*v i)=_
    rw [graphFluxRay,pressure t]
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,c,n,Fin.sum_univ_three]
    ring
  let f:=fun t:ℝ=>(x,p+t • v)
  have df:HasDerivAt f ((0:V),v) 0:=by
    refine (hasDerivAt_const (0:ℝ) x).prodMk ?_
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have f0:f 0=(x,p):=by simp [f]
  have D₁(i:Ix3):HasDerivAt (actualGraphOuterSameStationaryFlux G i∘f)
      (fderiv ℝ (actualGraphOuterSameStationaryFlux G i) (x,p) (0,v)) 0:=
    (D i).hasFDerivAt.comp_hasDerivAt_of_eq 0 df f0.symm
  have d:=HasDerivAt.fun_sum (u:=(Finset.univ:Finset Ix3))
    (fun i _=>(D₁ i).mul_const (v i))
  have e:(fun t:ℝ=>∑i:Ix3,
        (actualGraphOuterSameStationaryFlux G i∘f) t*v i)=graphFluxRay m P c n:=funext value
  rw [e] at d
  have d0:=d.unique (graphFluxRay_hasDerivAt m P c n Pp)
  have axis:((0:V),v)=(∑j:Ix3,v j • ((0:V),endUnitAxis j)):=by
    let L:=LinearMap.inr ℝ V V
    change L v=_
    calc
      _=L (∑ j:Ix3,v j • endUnitAxis j):=congrArg L (sum_smul_endUnitAxis v).symm
      _=_:=by rw [map_sum];exact Finset.sum_congr rfl (fun j _=>L.map_smul (v j) (endUnitAxis j))
  rw [axis] at d0
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using d0

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_stationary_pressure_jet_pays_its_own_full_slope_symbol_with_the_lorentz_rank_one_term
