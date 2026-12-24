import C30RTod5TheOneOriginalFilledEndIsTrappedByItsActualOppositePhysicalBarriersFromOnlyTheTrueRetainedRimsR2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "Slope" => SpaceModel→L[ℝ]ℝ

set_option maxHeartbeats 0 in
theorem c30rTod5_the_actual_stationary_local_flux_differentiates_in_the_same_event_and_slope_variables
    (G:Cov2)(read:SpaceModel→SpaceTimeModel)(q:SpaceModel)(p:Slope)
    (R:C30RTod5NativeStationaryComparisonRead G read q)
    (P:0<stationaryGraphPressure G (fun _ i=>p (endUnitAxis i)) (read q)):
    DifferentiableAt ℝ (c30rTod5StationaryFluxOfReadSlope G read) (q,p):=by
  let z:SpaceModel×Slope:= (q,p)
  let X:SpaceModel×Slope→SpaceTimeModel:=read∘Prod.fst
  let a (j:Ix3):SpaceModel×Slope→ℝ:=fun w=>w.2 (endUnitAxis j)
  let Q (i j:Ix4):SpaceModel×Slope→ℝ:=fun w=>(G (X w))⁻¹ i j
  let r:SpaceModel×Slope→ℝ:=fun w=>stationaryGraphPressure G (fun _ j=>a j w) (X w)
  have Xd:DifferentiableAt ℝ X z:=R.derivative.differentiableAt.comp z differentiableAt_fst
  have qd(i j:Ix4):DifferentiableAt ℝ (Q i j) z:=by
    have d:DifferentiableAt ℝ (fun y=>(G y)⁻¹ i j) (read q):=R.inverse i j
    exact d.comp z Xd
  have ad(i:Ix3):DifferentiableAt ℝ (a i) z:=
    ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).differentiableAt).comp z differentiableAt_snd
  have first(i:Ix4):DifferentiableAt ℝ (fun w=>∑j:Ix3,Q i j.succ w*a j w) z:=by
    apply DifferentiableAt.fun_sum
    intro j _
    exact (qd i j.succ).mul (ad j)
  have second:DifferentiableAt ℝ (fun w=>∑i:Ix3,∑j:Ix3,Q i.succ j.succ w*a i w*a j w) z:=by
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.fun_sum
    intro j _
    exact ((qd i.succ j.succ).mul (ad i)).mul (ad j)
  have rd:DifferentiableAt ℝ r z:=
    (((differentiableAt_const (c:=(0:ℝ))).sub (qd 0 0)).add
      ((differentiableAt_const (c:=(2:ℝ))).mul (first 0))).sub second
  have A:DifferentiableAt ℝ (chartVolumeDensity G∘X) z:=
    (chartVolume_differentiable G (read q) R.metric R.det).comp z Xd
  let f (i:Ix3):SpaceModel×Slope→ℝ:=fun w=>stationaryGraphSpatialFlux G (fun _ j=>a j w) (X w) i
  have fd(i:Ix3):DifferentiableAt ℝ (f i) z:=by
    have rp:0<r z:=P
    have a₀:DifferentiableAt ℝ (fun w=>(∑j:Ix3,Q i.succ j.succ w*a j w)-Q i.succ 0 w) z:=(first i.succ).sub (qd i.succ 0)
    have b₀:DifferentiableAt ℝ (fun w=>Real.sqrt (r w)) z:=rd.sqrt rp.ne'
    have nz:(fun w:SpaceModel×Slope=>Real.sqrt (r w)) z≠0:=(Real.sqrt_pos.2 rp).ne'
    have d:DifferentiableAt ℝ (fun w=>( (∑j:Ix3,Q i.succ j.succ w*a j w)-Q i.succ 0 w)/Real.sqrt (r w)) z:=
      by
        have Dv:DifferentiableAt ℝ (fun y:ℝ=>y⁻¹) (Real.sqrt (r z)):=differentiableAt_inv nz
        have Xv:DifferentiableAt ℝ (fun w=> (Real.sqrt (r w))⁻¹) z:=Dv.comp z b₀
        have e:(fun w:SpaceModel×Slope=>((∑j:Ix3,Q i.succ j.succ w*a j w)-Q i.succ 0 w)/Real.sqrt (r w))=
            (fun w:SpaceModel×Slope=>(∑j:Ix3,Q i.succ j.succ w*a j w)-Q i.succ 0 w)*
              (fun w:SpaceModel×Slope=>(Real.sqrt (r w))⁻¹):=by
          funext w
          exact div_eq_mul_inv _ _
        rw [e]
        exact a₀.mul Xv
    exact A.mul d
  have write:c30rTod5StationaryFluxOfReadSlope G read=(fun w=>∑i:Ix3,f i w • endUnitAxis i):=by
    funext w
    exact (sum_smul_endUnitAxis (c30rTod5StationaryFluxOfReadSlope G read w)).symm
  rw [write]
  apply DifferentiableAt.fun_sum
  intro i _
  exact (fd i).smul_const (endUnitAxis i)

set_option maxHeartbeats 0 in
/-- The slope, two height derivatives and joint flux derivative in
the contact argument are all from this physical graph and chart.
The only ambient direction kept fixed is the original stationary
time, whose metric is genuinely fixed on its written orbit. -/
theorem c30rTod5_every_smooth_spacelike_original_stationary_height_pays_its_own_physical_local_comparison_data
    (G:Cov2)(read:SpaceModel→SpaceTimeModel)(q:SpaceModel)(h:SpaceModel→ℝ)
    (R:C30RTod5NativeStationaryComparisonRead G read q)
    (O:Set SpaceModel)(oo:IsOpen O)(Q:q∈O)(hC:ContDiffOn ℝ 2 h O)
    (X:SpaceTimeModel→L[ℝ]SpaceModel)(e:∀ᶠ y in 𝓝 q,X (read y)=y)(xt:X (eAxis 0)=0)
    (steady:∀ᶠ t in 𝓝 (0:ℝ),G (normChartLine (read q) (eAxis 0) t)=G (read q))
    (Ps:0<stationaryGraphPressure G (fun _ i=>fderiv ℝ h q (endUnitAxis i)) (read q))
    (symbol:∀ w:Tangent,w≠0→0<spinPhysicalQuadratic
      (c30rTod5ActualPositiveStationarySymbol G (read q) (fderiv ℝ h q)) w) :
    let p:GraphSlopeField:=fun z i=>fderiv ℝ h (X z) (endUnitAxis i)
    ∃ J:C30RTod5PhysicalBarrierHeightJets G read q h,J.actual.p=p:=by
  intro p
  have xq:X (read q)=q:=e.self_of_nhds
  have dc:ContDiffAt ℝ 2 h q:=(hC q Q).contDiffAt (oo.mem_nhds Q)
  have dv:ContDiffAt ℝ 1 (fderiv ℝ h) q:=dc.fderiv_right (by norm_num)
  have H:DifferentiableAt ℝ (fderiv ℝ h) q:=dv.differentiableAt (by norm_num)
  have pD(i:Ix3):DifferentiableAt ℝ (fun z=>p z i) (read q):=by
    let ev:Slope→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)
    change DifferentiableAt ℝ (ev∘fderiv ℝ h∘X) (read q)
    have hx:DifferentiableAt ℝ (fderiv ℝ h) (X (read q)):=by rw [xq];exact H
    have d:DifferentiableAt ℝ (fderiv ℝ h∘(X:SpaceTimeModel→SpaceModel)) (read q):=hx.comp _ X.differentiableAt
    exact ev.differentiableAt.comp (read q) d
  have press:0<stationaryGraphPressure G p (read q):=by
    unfold stationaryGraphPressure at Ps ⊢
    simpa only [p,xq] using Ps
  have same:∀ᶠ y in 𝓝 q,∀ j,p (read y) j=fderiv ℝ h y (endUnitAxis j):=by
    filter_upwards [e] with y hy
    intro j
    change fderiv ℝ h (X (read y)) (endUnitAxis j)=_
    rw [hy]
  have st:∀ᶠ t in 𝓝 (0:ℝ),G (normChartLine (read q) (eAxis 0) t)=G (read q) ∧
      p (normChartLine (read q) (eAxis 0) t)=p (read q):=by
    filter_upwards [steady] with t ht
    refine ⟨ht,?_⟩
    have x:X (normChartLine (read q) (eAxis 0) t)=X (read q):=by simp [normChartLine,xt]
    funext i
    change fderiv ℝ h (X (normChartLine (read q) (eAxis 0) t)) (endUnitAxis i)=_
    rw [x]
  have near:∀ᶠ y in 𝓝 q,DifferentiableAt ℝ h y:=by
    filter_upwards [oo.eventually_mem Q] with y hy
    exact ((hC y hy).contDiffAt (oo.mem_nhds hy)).differentiableAt (by norm_num)
  let A:=c30rTod5StationaryFluxOfReadSlope G read
  have K:DifferentiableAt ℝ A (q,fderiv ℝ h q):=
    c30rTod5_the_actual_stationary_local_flux_differentiates_in_the_same_event_and_slope_variables G read _ _ R Ps
  exact ⟨⟨⟨p,same,pD,press,st⟩,near,_,H.hasFDerivAt,_,K.hasFDerivAt,symbol⟩,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_stationary_local_flux_differentiates_in_the_same_event_and_slope_variables
#print axioms EMClassification.Tod4.c30rTod5_every_smooth_spacelike_original_stationary_height_pays_its_own_physical_local_comparison_data
