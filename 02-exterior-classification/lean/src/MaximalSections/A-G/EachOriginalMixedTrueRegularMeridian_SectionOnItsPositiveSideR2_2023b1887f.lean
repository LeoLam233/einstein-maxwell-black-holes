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
variable {M S C D:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C][TopologicalSpace D]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- A true two-axis mixed material receiver, with its existing
possibly virtual angular mark but its physical positive graph,
reads the same original uncut maximal-section event in the
regular space/time coordinates. -/
theorem c30rTod5_both_actual_mixed_old_regular_meridians_read_the_same_true_old_graph_with_its_original_mark_and_unmodified_radius
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (mark:C≃ₜD)(J:Ω×D→M)(P:StationaryFlow C)(κ l η B:ℝ)(kp:0<κ)(ηp:0<η)
    (flight:∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (J ((r,r),mark w))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t w)))
    (event:∀s>l,∀w,(N.product (0,e.symm (s,w))).val=J ((Real.exp (-s),Real.exp (-s)),mark w))
    (i:D)(A:OriginalCountedPhysicalRindlerPatch H J κ i)(u:Q→ℝ)(h:ℝ×C→ℝ):
    let a:=mark.toOpenPartialHomeomorph.trans A.θ
    let R:=c30rTod6PhysicalNullRelabel 1 1
    let X:=A.X∘R
    let Y:=fun p:ℝ×Ω=>a.symm p.2
    let d:=fun p:ℝ×Ω=> -Real.log p.1
    let t:=fun p:ℝ×Ω=>κ*h (d p,Y p)
    let q:=fun p:ℝ×Ω=>e.symm (d p,P.eval (-h (d p,Y p)) (Y p))
    (∀s>l,∀y,u (e.symm (s,P.eval (-h (s,y)) y))=h (s,y))→
    (∀s>l,∀y,|h (s,y)|≤B)→
    ∃δ>0,∀p∈Ioo (0:ℝ) δ×ˢa.target,
      let Z:=c30rTod5CanonicalTravelSlots.symm (p.1*Real.sinh (t p),p.1*Real.cosh (t p),p.2)
      R Z∈A.O→ X Z=(N.product (u (q p),q p)).val:=by
  intro a R X Y d t q read height
  let D₀:=Real.exp (κ*B)
  let δ:=min (Real.exp (-l)) (min η (η/(1+D₀)))
  have Dp:0<D₀:=Real.exp_pos _
  have pp:0<1+D₀:=by linarith only [Dp]
  have δp:0<δ:=lt_min (Real.exp_pos _) (lt_min ηp (div_pos ηp pp))
  refine ⟨δ,δp,?_⟩
  intro p hp Z ZU
  let r:=p.1
  let T:=h (d p,Y p)
  let z:=c30rTod5CanonicalTravelSlots.symm (T,1,(0,0))
  have rp:0<r:=hp.1.1
  have rη:r<η:=hp.1.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rD:r<η/(1+D₀):=hp.1.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have rd:r<Real.exp (-l):=hp.1.2.trans_le (min_le_left _ _)
  have late:l< -Real.log r:=by
    have x:=Real.log_lt_log rp rd
    rw [Real.log_exp] at x
    linarith only [x]
  have ht:|T|≤B:=height (d p) late (Y p)
  have first:Real.exp (κ*T)≤D₀:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp ht).2 kp.le)
  have second:Real.exp (-(κ*T))≤D₀:=Real.exp_le_exp.mpr (by
    rw [←mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le.mpr (abs_le.mp ht).1) kp.le)
  have small:r*D₀<η:=by
    have l: r*(1+D₀)<η:=(lt_div_iff₀ pp).mp rD
    linarith only [l,rp]
  have ratio:(r*Real.exp (κ*T),r*Real.exp (-(κ*T)))∈truePositiveNormalSquare η:=by
    exact ⟨⟨mul_pos rp (Real.exp_pos _),(mul_le_mul_of_nonneg_left first rp.le).trans_lt small⟩,
      ⟨mul_pos rp (Real.exp_pos _),(mul_le_mul_of_nonneg_left second rp.le).trans_lt small⟩⟩
  have z0:axisRead 0 z=T:=rfl
  have z1:axisRead 1 z=1:=rfl
  have z2:axisRead 2 z=0:=rfl
  have z3:axisRead 3 z=0:=rfl
  have Rr:c30rTod5FiniteZoomMaterialRadius r z=r:=by simp [c30rTod5FiniteZoomMaterialRadius,z1]
  have Aa:c30rTod5FiniteZoomMaterialAngle p.2 r z=p.2:=by
    ext <;> simp [c30rTod5FiniteZoomMaterialAngle,z2,z3]
  have α:c30rTod5ActualRegularPositiveFiniteZoom κ r p.2 z=Z:=by
    simp [Z,c30rTod5ActualRegularPositiveFiniteZoom,c30rTod5NativeFiniteRindlerPoint,z0,z1,z2,z3,r,T,t]
  have scales:R (c30rTod5ActualRegularPositiveFiniteZoom κ r p.2 z)=
      c30rTod5LiftArmScreen p.2+r • actualTwoRatioRindlerShape 1 1 κ z:=
    (c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room 1 1 κ r kp rp p.2).2.1 z
  have actual:c30rTod5LiftArmScreen p.2+r • actualTwoRatioRindlerShape 1 1 κ z∈A.O:=(scales.symm ▸ (α.symm ▸ ZU))
  have Rp:c30rTod5FiniteZoomMaterialRadius r z∈Ioo (0:ℝ) η:=Rr.symm ▸ ⟨rp,rη⟩
  have Rl:l< -Real.log (c30rTod5FiniteZoomMaterialRadius r z):=by rw [Rr];exact late
  have Rq:(c30rTod5FiniteZoomMaterialRadius r z*Real.exp (κ*axisRead 0 z),c30rTod5FiniteZoomMaterialRadius r z*Real.exp (-(κ*axisRead 0 z)))∈truePositiveNormalSquare η:=by
    rw [Rr,z0]
    exact ratio
  have qZ:=c30rTod5_the_literal_mixed_normal_zoom_reads_the_same_marked_orbit_and_clock_at_every_point_of_its_actual_positive_window
    N e mark J κ η l r P flight event i A p.2 z Rp Rl Rq actual
  have oldRead:u (q p)=h (d p,Y p):=read (d p) late (Y p)
  change A.X (R Z)=_
  rw [←α,scales,qZ,Rr,Aa,z0,oldRead]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_both_actual_mixed_old_regular_meridians_read_the_same_true_old_graph_with_its_original_mark_and_unmodified_radius
