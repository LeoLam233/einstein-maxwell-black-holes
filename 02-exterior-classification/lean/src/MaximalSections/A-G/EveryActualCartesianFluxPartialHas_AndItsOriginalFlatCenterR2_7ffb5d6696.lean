import C30RTod5TheActualStationaryCartesianPressureRayPaysTheFullDerivativeSymbolFromItsOwnTrueInverseSpatialBlockR2
import integration_tod3.RestActualSpatialInverseEllipticity

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel

private theorem c30rTod5_derivative_of_the_actual_cartesian_flux_row_on_a_pressure_ray
    (m P c n b d:ℝ)(hP:0<P):
    HasDerivAt (fun t:ℝ=>m*(b+t*d)/Real.sqrt (P-(2*c)*t-n*t^2))
      (m/Real.sqrt P*(d+b*c/P)) 0:=by
  let p:ℝ→ℝ:=fun t=>P-(2*c)*t-n*t^2
  let f:ℝ→ℝ:=fun t=>m*(b+t*d)
  have t:HasDerivAt (fun t:ℝ=>t) 1 0:=hasDerivAt_id _
  have hu:HasDerivAt (fun t:ℝ=>(2*c)*t) (2*c) 0:=by simpa using t.const_mul (2*c)
  have hv:HasDerivAt (fun t:ℝ=>n*t^2) 0 0:=by simpa using (t.pow 2).const_mul n
  have hp:HasDerivAt p (-(2*c)) 0:=by
    have hp':HasDerivAt (fun t:ℝ=>P-(2*c)*t) (0-2*c) 0:=(hasDerivAt_const (0:ℝ) P).sub hu
    change HasDerivAt ((fun t:ℝ=>P-(2*c)*t)-(fun t:ℝ=>n*t^2)) (-(2*c)) 0
    convert hp'.sub hv using 1 <;> ring
  have hf:HasDerivAt f (m*d) 0:=by
    have hf':HasDerivAt (fun t:ℝ=>b+t*d) d 0:=by simpa using (t.mul_const d).const_add b
    exact hf'.const_mul m
  have p0:p 0=P:=by simp [p]
  have z:Real.sqrt P≠0:=(Real.sqrt_pos.mpr hP).ne'
  have hs:HasDerivAt (fun t=>Real.sqrt (p t)) ((-c)/Real.sqrt P) 0:=by
    have H:=(Real.hasDerivAt_sqrt (show p 0≠0 by rw [p0];exact hP.ne')).comp 0 hp
    change HasDerivAt (fun t=>Real.sqrt (p t)) ((1/(2*Real.sqrt (p 0)))* -(2*c)) 0 at H
    rw [p0] at H
    convert H using 1
    field_simp
  have H:=hf.div hs (show Real.sqrt (p 0)≠0 by rwa [p0])
  change HasDerivAt (fun t=>f t/Real.sqrt (p t)) _ 0
  convert H using 1
  rw [p0,show f 0=m*b by simp [f]]
  generalize hR:Real.sqrt P=R
  have Rn:R≠0:=by rwa [←hR]
  have RR:R^2=P:=by rw [←hR];exact Real.sq_sqrt hP.le
  rw [←RR]
  field_simp [Rn] <;> ring

/-- With the original pressure, each Hessian coefficient is
the actual inverse spatial entry plus the original positive
rank-one correction. This proves symmetry of the true
nondivergence principal matrix without altering the graph. -/
theorem c30rTod5_the_actual_stationary_cartesian_slope_symbol_rows_are_the_symmetric_physical_inverse_and_rank_one_slots
    (G:Cov2)(x p:V):
    let z:=actualGraphOuterZeroWrittenPoint x
    let q:=(G z)⁻¹
    let P:=stationaryGraphPressure G (fun _ i=>p i) z
    let m:=chartVolumeDensity G z
    let b:=fun i:Ix3=>(∑j:Ix3,q i.succ j.succ*p j)-q i.succ 0
    q.transpose=q→0<P→
    (∀i,DifferentiableAt ℝ (actualGraphOuterSameStationaryFlux G i) (x,p))→
    ∀i j:Ix3,fderiv ℝ (actualGraphOuterSameStationaryFlux G i) (x,p) (0,endUnitAxis j)=
      m/Real.sqrt P*(q i.succ j.succ+b i*b j/P):=by
  intro z q P m b sym Pp D i j
  let v:=endUnitAxis j
  let c:=∑i:Ix3,b i*v i
  let n:=∑i:Ix3,(∑j:Ix3,q i.succ j.succ*v j)*v i
  let d:=∑k:Ix3,q i.succ k.succ*v k
  have qs(i j:Ix4):q i j=q j i:=(congrArg (fun a:Matrix Ix4 Ix4 ℝ=>a i j) sym).symm
  have s10:q 1 0=q 0 1:=qs 1 0
  have s20:q 2 0=q 0 2:=qs 2 0
  have s30:q 3 0=q 0 3:=qs 3 0
  have s21:q 2 1=q 1 2:=qs 2 1
  have s31:q 3 1=q 1 3:=qs 3 1
  have s32:q 3 2=q 2 3:=qs 3 2
  have i0:(0:Ix3).succ=(1:Ix4):=rfl
  have i1:(1:Ix3).succ=(2:Ix4):=rfl
  have i2:(2:Ix3).succ=(3:Ix4):=rfl
  have pressure (t:ℝ):stationaryGraphPressure G (fun _ k=>(p+t • v) k) z=P-(2*c)*t-n*t^2:=by
    unfold P c n b stationaryGraphPressure
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Fin.sum_univ_three,i0,i1,i2,
      show (G z)⁻¹=q from rfl,s10,s20,s30,s21,s31,s32]
    ring
  let f:=fun t:ℝ=>(x,p+t • v)
  have f0:f 0=(x,p):=by simp [f]
  have df:HasDerivAt f ((0:V),v) 0:=by
    refine (hasDerivAt_const (0:ℝ) x).prodMk ?_
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have D₁:HasDerivAt (actualGraphOuterSameStationaryFlux G i∘f)
      (fderiv ℝ (actualGraphOuterSameStationaryFlux G i) (x,p) (0,v)) 0:=
    (D i).hasFDerivAt.comp_hasDerivAt_of_eq 0 df f0.symm
  have sameRow:actualGraphOuterSameStationaryFlux G i∘f=
      (fun t:ℝ=>m*(b i+t*d)/Real.sqrt (P-(2*c)*t-n*t^2)):=by
    funext t
    change m*(((∑k:Ix3,q i.succ k.succ*(p+t • v) k)-q i.succ 0)/
      Real.sqrt (stationaryGraphPressure G (fun _ k=>(p+t • v) k) z))=_
    rw [pressure t]
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,b,d,Fin.sum_univ_three]
    ring
  have ax(k:Ix3):v k=(if k=j then 1 else 0):=by by_cases e:k=j <;> simp [v,endUnitAxis,e,Ne.symm]
  have dc:d=q i.succ j.succ:=by
    unfold d
    simp_rw [ax,mul_ite,mul_one,mul_zero]
    simp
  have cc:c=b j:=by
    unfold c
    simp_rw [ax,mul_ite,mul_one,mul_zero]
    simp
  rw [sameRow] at D₁
  have ret:=D₁.unique (c30rTod5_derivative_of_the_actual_cartesian_flux_row_on_a_pressure_ray m P c n (b i) d Pp)
  simpa only [dc,cc,v] using ret

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_stationary_cartesian_slope_symbol_rows_are_the_symmetric_physical_inverse_and_rank_one_slots
