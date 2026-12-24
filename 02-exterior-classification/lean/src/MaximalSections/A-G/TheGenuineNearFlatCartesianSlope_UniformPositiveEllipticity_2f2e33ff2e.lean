import C30RTod5TheOneActualStationaryHarmonicFluxIsSmoothInItsFullOriginalMetricAndPressureCoordinatesR4
import C30RTod5EveryActualCartesianFluxPartialHasItsSymmetricPhysicalRankOneSymbolAndItsOriginalFlatCenterR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

/-- At a fixed base point only the slope is varied. The constant
coefficient in this calculation is exactly the metric value of
the true stationary flux at that point. The real spatial derivative
of the metric is retained separately in the composed equation. -/
theorem c30rTod5_the_same_native_stationary_metric_slope_symbol_is_symmetric_and_uniformly_elliptic_in_its_true_outer_chamber
    (B:Mat)(p:V)(S:B.transpose=B)(D:B.det< -(1/4:ℝ))
    (P₀:0<c30rTod5OldStationaryMetricPressure (B,p))
    (P₁:c30rTod5OldStationaryMetricPressure (B,p)≤2)
    (eps:∀v:V,(1/2:ℝ)*‖v‖^2≤∑i:Ix3,∑j:Ix3,(B⁻¹) i.succ j.succ*v i*v j):
    let a:=fun i j:Ix3=>fderiv ℝ (c30rTod5OldStationaryMetricFlux i) (B,p) (0,endUnitAxis j)
    (∀i j,a i j=a j i) ∧
    ∀v:V,(1/8:ℝ)*‖v‖^2≤∑i:Ix3,(∑j:Ix3,a i j*v j)*v i:=by
  intro a
  let g:Cov2:=fun _=>B
  let z:=actualGraphOuterZeroWrittenPoint 0
  let q:=B⁻¹
  let P:=c30rTod5OldStationaryMetricPressure (B,p)
  let m:=chartVolumeDensity g z
  let F:=fun i:Ix3=>actualGraphOuterSameStationaryFlux g i
  let b:=fun i:Ix3=>(∑j:Ix3,q i.succ j.succ*p j)-q i.succ 0
  have qsym:q.transpose=q:=by unfold q;rw [Matrix.transpose_nonsing_inv,S]
  have qij(i j:Ix4):q i j=q j i:=
    (congrArg (fun X:Mat=>X i j) qsym).symm
  have neg:B.det<0:=D.trans (by norm_num)
  have o:(B,p)∈c30rTod5OldStationaryMetricPressureDomain:=⟨neg,P₀⟩
  have O:=c30rTod5_the_actual_cartesian_stationary_flux_has_one_open_smooth_metric_pressure_domain
  have ΦD (i:Ix3):DifferentiableAt ℝ (c30rTod5OldStationaryMetricFlux i) (B,p):=
    ((O.2.2 i).contDiffAt (O.1.mem_nhds o)).differentiableAt (by simp)
  have f (i:Ix3):F i=(fun w:V×V=>c30rTod5OldStationaryMetricFlux i (B,w.2)):=by
    funext w
    change actualGraphOuterSameStationaryFlux (fun _=>B) i w=
      c30rTod5OldStationaryMetricFlux i (B,w.2)
    rw [←c30rTod5_the_cartesian_flux_is_the_literally_same_frozen_stationary_full_jet (fun _=>B) i w]
    rfl
  let H:V×V→L[ℝ](Mat×V):=(0:V×V→L[ℝ]Mat).prod (ContinuousLinearMap.snd ℝ V V)
  have hd:HasFDerivAt (fun w:V×V=>(B,w.2)) H (0,p):=
    (hasFDerivAt_const (c:=B) ((0:V),p)).prodMk (ContinuousLinearMap.snd ℝ V V).hasFDerivAt
  have dx (i:Ix3):HasFDerivAt (F i) ((fderiv ℝ (c30rTod5OldStationaryMetricFlux i) (B,p)).comp H) (0,p):=by
    rw [f i]
    exact (ΦD i).hasFDerivAt.comp (0,p) hd
  have row(i j:Ix3):fderiv ℝ (F i) (0,p) (0,endUnitAxis j)=a i j:=by
    rw [(dx i).fderiv]
    rfl
  have gP:stationaryGraphPressure g (fun _ i=>p i) z=P:=rfl
  have pp:0<stationaryGraphPressure g (fun _ i=>p i) z:=by rw [gP];exact P₀
  have rowSym:=c30rTod5_the_actual_stationary_cartesian_slope_symbol_rows_are_the_symmetric_physical_inverse_and_rank_one_slots
    g 0 p qsym pp (fun i=>(dx i).differentiableAt)
  have each(i j:Ix3):a i j=m/Real.sqrt P*(q i.succ j.succ+b i*b j/P):=by
    rw [←row i j]
    exact rowSym i j
  have d0:(1/2:ℝ)≤m:=by
    change (1/2:ℝ)≤Real.sqrt |B.det|
    rw [abs_of_neg neg]
    exact Real.le_sqrt_of_sq_le (by nlinarith only [D])
  have r0:0<Real.sqrt P:=Real.sqrt_pos.mpr P₀
  have r2:Real.sqrt P≤2:=by
    exact (Real.sqrt_le_sqrt (P₁.trans (by norm_num:(2:ℝ)≤4))).trans_eq (by norm_num)
  have l0:(1/4:ℝ)≤m/Real.sqrt P:=by
    apply (le_div_iff₀ r0).mpr
    linarith only [d0,r2]
  refine ⟨fun i j=>?_,?_⟩
  · rw [each i j,each j i,qij i.succ j.succ,mul_comm (b i) (b j)]
  · intro v
    let c:=∑i:Ix3,b i*v i
    let n:=∑i:Ix3,(∑j:Ix3,q i.succ j.succ*v j)*v i
    have nn:(1/2:ℝ)*‖v‖^2≤n:=by
      have eq:n=∑i:Ix3,∑j:Ix3,(B⁻¹) i.succ j.succ*v i*v j:=by
        unfold n
        rw [Finset.sum_congr rfl (fun i _=>Finset.sum_mul _ _ _)]
        refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
        unfold q
        ring
      rw [eq]
      exact eps v
    have l:(1/2:ℝ)*‖v‖^2≤n+c^2/P:=
      nn.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) P₀.le))
    have symbol:=c30rTod5_the_real_stationary_pressure_jet_pays_its_own_full_slope_symbol_with_the_lorentz_rank_one_term
      g 0 p v qsym pp (fun i=>(dx i).differentiableAt)
    have symbol' :(∑i:Ix3,(∑j:Ix3,a i j*v j)*v i)=m/Real.sqrt P*(n+c^2/P):=by
      rw [←show (∑i:Ix3,(∑j:Ix3,fderiv ℝ (F i) (0,p) (0,endUnitAxis j)*v j)*v i)=
          (∑i:Ix3,(∑j:Ix3,a i j*v j)*v i) by simp only [row]]
      exact symbol
    rw [symbol']
    calc
      _=(1/4:ℝ)*((1/2:ℝ)*‖v‖^2):=by ring
      _≤_:=mul_le_mul l0 l (by positivity) (l0.trans' (by norm_num))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_stationary_metric_slope_symbol_is_symmetric_and_uniformly_elliptic_in_its_true_outer_chamber
