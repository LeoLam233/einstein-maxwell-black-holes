import C30RTod5TheActualOrdinaryPositiveGravityStationaryClockKeepsItsPreciseTwoNormalRatioAndItsOwnTrueBoostAtEveryRealTime
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M U:Type*}[TopologicalSpace M][ChartedSpace E M] [TopologicalSpace U][ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
  {H:ClassificationInput (M:=M) (S:=U)}

/-- On the unmodified ordinary positive-gravity end, canceling the
same physical angular action leaves the old Gaussian generator at a
fixed positive radius. Its real timelike velocity has the same
square for either chosen orientation of material time. -/
theorem c30rTod5_the_real_unmodified_ordinary_band_has_timelike_time_one_velocity_from_its_same_rotating_gaussian_writer
    {Y:Type*}[TopologicalSpace Y](J:ℝ→ℝ×Y→M)(P:StationaryFlow Y)
    (θ:OpenPartialHomeomorph Y Ω)(r v σ:ℝ)(sg:σ^2=1)(y:Y)(ys:y∈θ.source)
    (flight:∀s a y,H.flow.eval (σ*s) (J r (a,y))=J r (a+s,P.eval s y)):
    let X(z:E):M:=J (z 1) (z 0,θ.symm (z 2,z 3))
    let z:=c30rTod5CanonicalTravelSlots.symm (v,r,θ y)
    let c(t:ℝ):M:=H.flow.eval t (J r (v,P.eval (-(σ*t)) y))
    MDifferentiableAt STModel STModel X z →
    restMassActualNativeSpacetimeTensorPull X H.g z 0 0<0 →
    MDifferentiableAt RModel STModel c 0 ∧ H.g (c 0) (velocity c 0) (velocity c 0)<0 :=by
  intro X z c xd h
  let L:=c30rTod5CanonicalTravelSlots
  let a(t:ℝ):E:=L.symm (v+σ*t,r,θ y)
  have a₀:a 0=z:=by change L.symm (v+σ*0,r,θ y)=_;rw [mul_zero,add_zero] <;> rfl
  have eq:c=X∘a:=by
    funext t
    have H:=flight (σ*t) v (P.eval (-(σ*t)) y)
    have time:σ*(σ*t)=t:=by linear_combination t*sg
    have zero:P.eval (σ*t) (P.eval (-(σ*t)) y)=y:=by rw [←P.add,add_neg_cancel,P.zero]
    rw [time,zero] at H
    change c t=X (a t)
    change c t=J r (v+σ*t,θ.symm (θ y))
    rw [θ.left_inv ys]
    exact H
  have ad:HasDerivAt a (L.symm (σ,0,0)) 0:=by
    have td:HasDerivAt (fun t:ℝ=>v+σ*t) σ 0:=by
      convert (((hasDerivAt_id (0:ℝ)).const_mul σ).const_add v) using 1 <;> first | rfl | simp [id]
    exact (L.symm:(ℝ×ℝ×Ω)→L[ℝ]E).hasFDerivAt.comp_hasDerivAt 0
      (td.prodMk (hasDerivAt_const (0:ℝ) (r,θ y)))
  have leg:fderiv ℝ a 0 1=σ • eAxis 0:=by
    rw [ad.hasFDerivAt.fderiv]
    change (1:ℝ) • L.symm (σ,0,0)=_
    rw [one_smul]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [eAxis,L,c30rTod5CanonicalTravelSlots] <;> rfl
  have xD:MDifferentiableAt STModel STModel X (a 0):=a₀.symm ▸ xd
  have aD:MDifferentiableAt RModel STModel a 0:=ad.differentiableAt.mdifferentiableAt
  refine ⟨eq.symm ▸ xD.comp 0 aD,?_⟩
  let w:E:=(mfderiv STModel STModel X z:E→L[ℝ]E) (eAxis 0)
  have c₀:c 0=X z:=by rw [eq,Function.comp_apply,a₀]
  have vel:velocity c 0=σ • w:=by
    change (mfderiv RModel STModel c 0:ℝ→L[ℝ]E) 1=_
    rw [eq,mfderiv_comp 0 xD aD,mfderiv_eq_fderiv]
    change (mfderiv STModel STModel X (a 0):E→L[ℝ]E) (fderiv ℝ a 0 1)=_
    rw [leg,a₀]
    let D:E→L[ℝ]E:=mfderiv STModel STModel X z
    exact D.map_smul σ (eAxis 0)
  let g:E→L[ℝ]E→L[ℝ]ℝ:=H.g (X z)
  have gh:g w w<0:=h
  have sq:g (σ • w) (σ • w)=g w w:=by
    rw [g.map_smul σ w,ContinuousLinearMap.smul_apply,(g w).map_smul σ w]
    change σ*(σ*(g w w))=g w w
    linear_combination (g w w)*sg
  rw [c₀,vel]
  change g (σ • w) (σ • w)<0
  rwa [sq]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_unmodified_ordinary_band_has_timelike_time_one_velocity_from_its_same_rotating_gaussian_writer
