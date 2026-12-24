import C30RTod5TheLiteralFiniteNormalAndAngularZoomReadsTheSameOriginalTimeInItsRegularSignedPhysicalRoomR3
import C30RTod5TheSameTrueOrdinaryOrMixedFiniteZoomReadsTheExactOriginalCorotatingProductAtEachActualWrittenPoint

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds ClassificationInput
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- One actual ordinary positive meridian in the true signed regular
coordinates is still the original old maximal graph: it reads the
same recut label, height and original material log on its positive
side. The ordinary unequal normal calibrations stay fixed by κ. -/
theorem c30rTod5_the_true_ordinary_regular_meridian_and_its_same_corotating_height_have_their_exact_old_section_event_for_every_small_actual_radius
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (J:ℝ→ℝ×C→M)(P:StationaryFlow C)(κ σ l η:ℝ)(kp:0<κ)(ss:σ^2=1)(ηp:0<η)
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
    (i:C)(u:Q→ℝ)(h:ℝ×C→ℝ):
    let a:=chartAt Ω i
    let μ:=Real.sqrt (κ/2)
    let R:=c30rTod6PhysicalNullRelabel μ μ⁻¹
    let X:=(actualArmSpacetimeRead J κ i)∘R
    let Y:=fun p:ℝ×Ω=>a.symm p.2
    let d:=fun p:ℝ×Ω=> -Real.log p.1
    let t:=fun p:ℝ×Ω=>κ*(σ*h (d p,Y p))
    let q:=fun p:ℝ×Ω=>e.symm (d p,P.eval (σ*(-h (d p,Y p))) (Y p))
    (∀s>l,∀y,u (e.symm (s,P.eval (σ*(-h (s,y))) y))=h (s,y))→
    ∃δ>0,∀p∈Ioo (0:ℝ) δ×ˢa.target,
      X (c30rTod5CanonicalTravelSlots.symm (p.1*Real.sinh (t p),p.1*Real.cosh (t p),p.2))=
        (N.product (u (q p),q p)).val:=by
  intro a μ R X Y d t q read
  let δ:=min (Real.exp (-l)) (min 1 (η/((κ/2)+1)))
  have pp:0<κ/2+1:=by linarith only [kp]
  have δp:0<δ:=lt_min (Real.exp_pos _) (lt_min zero_lt_one (div_pos ηp pp))
  refine ⟨δ,δp,?_⟩
  intro p hp
  let r:=p.1
  let T:=σ*h (d p,Y p)
  let z:=c30rTod5CanonicalTravelSlots.symm (T,1,(0,0))
  have rp:0<r:=hp.1.1
  have r1:r<1:=hp.1.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rη:r<η/((κ/2)+1):=hp.1.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have rd:r<Real.exp (-l):=hp.1.2.trans_le (min_le_left _ _)
  have late:l< -Real.log r:=by
    have s:=Real.log_lt_log rp rd
    rw [Real.log_exp] at s
    linarith only [s]
  have small:(κ/2)*r^2<η:=by
    have f:= (lt_div_iff₀ pp).mp rη
    have g:r^2≤r:=by nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr r1.le)]
    have j:=mul_le_mul_of_nonneg_left g (half_pos kp).le
    nlinarith only [f,j,rp]
  have z0:axisRead 0 z=T:=rfl
  have z1:axisRead 1 z=1:=rfl
  have z2:axisRead 2 z=0:=rfl
  have z3:axisRead 3 z=0:=rfl
  have Rr:c30rTod5FiniteZoomMaterialRadius r z=r:=by simp [c30rTod5FiniteZoomMaterialRadius,z1]
  have Aa:c30rTod5FiniteZoomMaterialAngle p.2 r z=p.2:=by
    ext <;> simp [c30rTod5FiniteZoomMaterialAngle,z2,z3]
  have α:c30rTod5ActualRegularPositiveFiniteZoom κ r p.2 z=
    c30rTod5CanonicalTravelSlots.symm (p.1*Real.sinh (t p),p.1*Real.cosh (t p),p.2):=by
    simp [c30rTod5ActualRegularPositiveFiniteZoom,c30rTod5NativeFiniteRindlerPoint,z0,z1,z2,z3,r,T,t]
  have aU:c30rTod5FiniteZoomMaterialAngle p.2 r z∈a.target:=Aa.symm ▸ hp.2
  have rP:0<c30rTod5FiniteZoomMaterialRadius r z:=Rr.symm ▸ rp
  have Rl:l< -Real.log (c30rTod5FiniteZoomMaterialRadius r z):=by rw [Rr];exact late
  have Rs:(κ/2)*(c30rTod5FiniteZoomMaterialRadius r z)^2<η:=by rw [Rr];exact small
  have qZ:=c30rTod5_the_literal_ordinary_gaussian_zoom_reads_the_same_rebased_orbit_and_clock_at_every_point_of_its_actual_positive_window
    N e J P κ σ l η r kp ss flight event i p.2 z rP Rl Rs aU
  have scales: R (c30rTod5ActualRegularPositiveFiniteZoom κ r p.2 z)=
    c30rTod5LiftArmScreen p.2+r • actualTwoRatioRindlerShape μ μ⁻¹ κ z:=
    (c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room μ μ⁻¹ κ r kp rp p.2).2.1 z
  have oldRead:u (q p)=h (d p,Y p):=read (d p) late (Y p)
  have twice:σ*T=h (d p,Y p):=by
    change σ*(σ*h (d p,Y p))=_
    linear_combination (h (d p,Y p))*ss
  change actualArmSpacetimeRead J κ i (R (c30rTod5CanonicalTravelSlots.symm (p.1*Real.sinh (t p),p.1*Real.cosh (t p),p.2)))=_
  rw [←α,scales,qZ,Rr,Aa,z0,twice,oldRead]
  have ht:-T=σ*(-h (d p,Y p)):=by simp [T,mul_neg]
  rw [ht]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_ordinary_regular_meridian_and_its_same_corotating_height_have_their_exact_old_section_event_for_every_small_actual_radius
