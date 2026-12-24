import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_COLLAR_FORWARD_OVERLAP_SMOOTH_R5
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SMOOTH_ON_FROM_EXACT_OBSERVATIONS

/-! The true inverse uses the same physical signed time, the
actual Cartesian radius, and the original normalized Cartesian
direction. Its smoothness is also valid at the old poles. -/
namespace EMClassification.MPCenters
open Set Function Filter TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_exterior_to_native_signed_inverse_smoothOn
    (P:MPCenters k) (i:Fin k) (ε δ:ℝ) (d:0<δ) (n:KNUnitDirection)
    (sep:∀r∈Ioo (0:ℝ) δ,∀n:KNUnitDirection,∀j:Fin k,j≠i→
      P.actualMPBlowupPosition i r n.val≠P.center j) :
    let U:=knSignedOpenRadial (-δ) δ
    let X:=MPActualSignedCollar δ
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
    ContMDiffOn STModel STModel ∞ e.symm e.target := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
  let Y:=P.actualMPExteriorOpen
  let V:=modelWithCornersSelf ℝ Spatial
  let y:=fun x:Y=>normMPNativeSpatialProjection x.val
  let r:=fun x:Y=>mpActualAmbientRadius (P.center i) (y x)
  let η:=mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i)
  let w:=fun x:Y=>axisRead 0 x.val+ε*η (r x)
  let n₀:=fun j:Ix3=>fun x:Y=>(r x)⁻¹*(y x j-P.center i j)
  change ContMDiffOn STModel STModel ∞ e.symm e.target
  apply kn_actual_native_smoothOn_from_same_five_observations STModel U e.symm e.target e.open_target
    e.continuousOn_symm
  have yC : ContMDiff STModel V ∞ y :=
    (normMPNativeSpatialProjection.contDiff.contMDiff).comp (contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=Y))
  have tC : ContMDiff STModel RModel ∞ (fun x:Y=>axisRead 0 x.val) :=
    (axisRead 0).contDiff.contMDiff.comp (contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=Y))
  have rC (x:Y) : ContMDiffAt STModel RModel ∞ r x ∧ 0<r x := by
    have H:=norm_MP_actual_ambient_radius_smooth_away (P.center i) (y x)
      (P.actual_mp_exterior_in_original_spatial_model x i)
    exact ⟨H.1.contMDiffAt.comp x yC.contMDiffAt,H.2⟩
  have wC (x:Y) : ContMDiffAt STModel RModel ∞ w x := by
    have H := ((mp_actual_original_signed_clock_primitive_smooth_on_positive_radius
      (P.mass i) (P.actualMPRegularBase i)) (r x) (rC x).2).contDiffAt (Ioi_mem_nhds (rC x).2)
    exact tC.contMDiffAt.add (contMDiffAt_const.mul (H.contMDiffAt.comp x (rC x).1))
  have nC (j:Ix3) (x:Y) : ContMDiffAt STModel RModel ∞ (n₀ j) x := by
    have S := (((ContinuousLinearMap.proj (R:=ℝ) j : Spatial→L[ℝ]ℝ).contDiff.contMDiff).comp yC).contMDiffAt (x:=x)
    have I : ContMDiffAt RModel RModel ∞ (fun r:ℝ=>r⁻¹) (r x) :=
      (show ContDiffAt ℝ ∞ (fun t:ℝ=>t⁻¹) (r x) from by
        rw [show (fun t:ℝ=>t⁻¹)=((fun _:ℝ=>(1:ℝ))/(id:ℝ→ℝ)) by
          funext t
          exact (one_div t).symm]
        exact contDiffAt_const.div contDiffAt_id (rC x).2.ne').contMDiffAt
    exact (I.comp x (rC x).1).mul (S.sub contMDiffAt_const)
  intro j x X₀
  have near : ∀ᶠ z in 𝓝 x,z∈e.target := e.open_target.mem_nhds X₀
  have invRead (z:Y) (Z:z∈e.target) :=
    P.mp_actual_signed_exterior_transition_reads_same_inverse_physical_point i ε δ d n sep z Z
  have R (z:Y) (Z:z∈e.target) (k:Ix3) : (e.symm z).2.2.val k=n₀ k z :=
    congrArg (fun m:KNUnitDirection=>m.val k) (invRead z Z).2.2
  refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun a=>?_ ) l) j
  · apply ContMDiffAt.contMDiffWithinAt
    apply (wC x).congr_of_eventuallyEq
    exact near.mono (fun z Z=>(invRead z Z).1)
  · apply ContMDiffAt.contMDiffWithinAt
    apply (rC x).1.congr_of_eventuallyEq
    exact near.mono (fun z Z=>(invRead z Z).2.1)
  · apply ContMDiffAt.contMDiffWithinAt
    apply (nC a x).congr_of_eventuallyEq
    exact near.mono (fun z Z=>R z Z a)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_exterior_to_native_signed_inverse_smoothOn
