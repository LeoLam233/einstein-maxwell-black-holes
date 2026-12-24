import TOD2_REALIZATION_KN_ACTUAL_NATIVE_ALL_OBSERVATIONS_TEST_R2
import TOD2_REALIZATION_KN_ACTUAL_OBSERVER_CURVE_TRUE_SLOTS_R10

/-! The velocity-defining curve is jointly smooth in the original
exterior, not just smooth for a frozen radius or away from the poles. -/
namespace EMClassification.KNConverse
open Set Function Filter
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

private theorem sameObserverAngularSpeed_contDiffAt (P:Parameters) (r s:ℝ)
    (B0:azimuthB P r s≠0) :
    ContDiffAt ℝ ∞ (fun x:ℝ×ℝ=>horizonShift P x.1 x.2) (r,s) := by
  unfold horizonShift
  apply ContDiffAt.div
  · simp only [radialDelta,radialA]
    fun_prop
  · simp only [azimuthB,radialDelta,radialA]
    fun_prop
  · exact B0

private theorem kn_observer_curve_continuous_from_its_actual_product_rotation
    (P:Parameters) (w:ℝ×KNExteriorCarrier P→ℝ) (C:Continuous w) :
    Continuous (fun z:ℝ×KNExteriorCarrier P=>
      (z.2.1+z.1,z.2.2.1,knRotateUnitDirection (w z) z.2.2.2):ℝ×KNExteriorCarrier P→KNExteriorCarrier P) := by
  have Ct : Continuous (fun z:ℝ×KNExteriorCarrier P=>z.2.1+z.1) :=
    (continuous_fst.comp continuous_snd).add continuous_fst
  have R : Continuous (fun z:ℝ×KNExteriorCarrier P=>z.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have N : Continuous (fun z:ℝ×KNExteriorCarrier P=>z.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have rot : Continuous (fun z:ℝ×KNExteriorCarrier P=>knRotateUnitDirection (w z) z.2.2.2) :=
    kn_actual_unit_direction_rotation_continuous.comp (C.prodMk N)
  exact Ct.prodMk (R.prodMk rot)

theorem kn_actual_native_observer_curve_jointly_smooth (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) :=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiff (RModel.prod STModel) STModel ∞
      (fun x:ℝ×KNExteriorCarrier P=>knActualBLObserverCurve P x.2 x.1) := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) :=
    actualLinearReceivingChartedSpace knProductToPublishedModel
  let I:=RModel.prod STModel
  let X:=ℝ×KNExteriorCarrier P
  let f:=fun x:X=>knActualBLObserverCurve P x.2 x.1
  let r:=fun x:X=>x.2.2.1.val
  let n:=fun x:X=>x.2.2.2
  let w0:=fun x:X=>horizonShift P (r x) (actualAxisSquare (n x).val)
  let a:=fun x:X=>w0 x*x.1
  change ContMDiff I STModel ∞ f
  have obs (i:Fin 5) := kn_actual_native_observations_smooth_in_published_atlas P i
  have D (i:Fin 5) : ContMDiff I RModel ∞ (fun x:X=>knExteriorGenuineObservations P i x.2) :=
    (obs i).comp contMDiff_snd
  have R : ContMDiff I RModel ∞ r := D 1
  have N (i:Fin 3) : ContMDiff I RModel ∞ (fun x:X=>(n x).val i) := D i.succ.succ
  have Sq : ContMDiff I RModel ∞ (fun x:X=>actualAxisSquare (n x).val) := by
    unfold actualAxisSquare
    simp only [pow_two]
    exact ((N 0).smul (N 0)).add ((N 1).smul (N 1))
  have W : ContMDiff I RModel ∞ w0 := by
    intro x
    let s:=actualAxisSquare (n x).val
    have one : actualSphereSquare (n x).val=1 := by
      simpa only [actualSphereSquare,spatialDot,Fin.sum_univ_three,←pow_two] using (n x).property
    have s0 : 0≤s := by unfold s actualAxisSquare; positivity
    have s1 : s≤1 := by
      unfold s actualAxisSquare
      unfold actualSphereSquare at one
      nlinarith only [one,sq_nonneg ((n x).val 2)]
    obtain ⟨rr,_,_,B,_⟩:=
      kn_original_bl_exterior_positivity_and_radial_cap P (r x) s x.2.2.1.property s0 s1
    have bp := (pow_pos rr 4).trans_le B
    exact (sameObserverAngularSpeed_contDiffAt P (r x) s bp.ne').contMDiffAt.comp x
      ((R.prodMk_space Sq).contMDiffAt)
  have A : ContMDiff I RModel ∞ a := W.smul contMDiff_fst
  have Ct : ContMDiff I RModel ∞ (fun x:X=>x.2.1+x.1) := (D 0).add contMDiff_fst
  have Fa : Continuous f := kn_observer_curve_continuous_from_its_actual_product_rotation P a A.continuous
  apply kn_actual_smooth_into_published_atlas_from_exact_observations I P f Fa
  have S : ContMDiff I RModel ∞ (fun x:X=>Real.sin (a x)) :=
    Real.contDiff_sin.contMDiff.comp A
  have C : ContMDiff I RModel ∞ (fun x:X=>Real.cos (a x)) :=
    Real.contDiff_cos.contMDiff.comp A
  intro i
  fin_cases i
  · exact Ct
  · exact R
  · change ContMDiff I RModel ∞ (fun x:X=>Real.cos (a x)*(n x).val 0-Real.sin (a x)*(n x).val 1)
    exact (C.smul (N 0)).sub (S.smul (N 1))
  · change ContMDiff I RModel ∞ (fun x:X=>Real.sin (a x)*(n x).val 0+Real.cos (a x)*(n x).val 1)
    exact (S.smul (N 0)).add (C.smul (N 1))
  · exact N 2

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_observer_curve_jointly_smooth
