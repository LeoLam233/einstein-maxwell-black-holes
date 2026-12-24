import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_CUTOFF_AND_SMOOTH_ANGULAR

/-! True smooth BL rows of a single ingoing physical observer. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel

private theorem actualMixedKNObserverAngularSpeed_contDiffAt (P:Parameters) (r s:ℝ)
    (B0:azimuthB P r s≠0) :
    ContDiffAt ℝ ∞ (fun x:ℝ×ℝ=>horizonShift P x.1 x.2) (r,s) := by
  unfold horizonShift
  apply ContDiffAt.div
  · simp only [radialDelta,radialA]
    fun_prop
  · simp only [azimuthB,radialDelta,radialA]
    fun_prop
  · exact B0

def knActualOnlyIngoingBLObserverTime (P:Parameters) (ρ:ℝ) (x:KNExteriorCarrier P) : ℝ :=
  1+knActualOnlyIngoingBump P ρ x.2.1.val*(radialA P x.2.1.val/radialDelta P x.2.1.val)

def knActualOnlyIngoingBLObserverRadial (P:Parameters) (ρ:ℝ) (x:KNExteriorCarrier P) : ℝ :=
  -(knActualOnlyIngoingBump P ρ x.2.1.val)

def knActualOnlyIngoingBLObserverAxial (P:Parameters) (ρ:ℝ) (x:KNExteriorCarrier P) : ℝ :=
  let r:=x.2.1.val
  let χ:=knActualOnlyIngoingBump P ρ r
  (1-χ)*horizonShift P r (actualAxisSquare x.2.2.val)+χ*(P.spin/radialA P r+P.spin/radialDelta P r)

theorem kn_actual_original_BL_true_only_ingoing_observer_exists_continuously
    (P:Parameters) (ρ:ℝ) (hρ:0<ρ) :
    let X:=KNExteriorCarrier P
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∃V:(x:X)→TVec x,ContinuousDirection V ∧ ∀x:X,knActualNativeBLVelocity P x (V x)=
      ((knActualOnlyIngoingBLObserverTime P ρ x,knActualOnlyIngoingBLObserverRadial P ρ x),
        fun j=>knActualOnlyIngoingBLObserverAxial P ρ x*actualAxisTangent x.2.2.val j) := by
  intro X
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let r:=fun x:X=>x.2.1.val
  let χ:=fun x:X=>knActualOnlyIngoingBump P ρ (r x)
  let s:=fun x:X=>actualAxisSquare x.2.2.val
  have obs (j:Fin 5):ContMDiff STModel RModel ∞ (knExteriorGenuineObservations P j) :=
    kn_actual_native_observations_smooth_in_published_atlas P j
  have R : ContMDiff STModel RModel ∞ r:=obs 1
  have Cχ : ContMDiff STModel RModel ∞ χ :=
    ((kn_actual_only_ingoing_bump_smooth_and_exact_plateaux P ρ hρ).1.contMDiff).comp R
  have Cs : ContMDiff STModel RModel ∞ s := by
    have N (j:Ix3) : ContMDiff STModel RModel ∞ (fun x:X=>x.2.2.val j):=obs j.succ.succ
    change ContMDiff STModel RModel ∞ (fun x:X=>(x.2.2.val 0)^2+(x.2.2.val 1)^2)
    simp only [pow_two]
    exact ((N 0).mul (N 0)).add ((N 1).mul (N 1))
  have AA : ContDiff ℝ ∞ (radialA P) := by unfold radialA;fun_prop
  have DD : ContDiff ℝ ∞ (radialDelta P) := by unfold radialDelta radialA;fun_prop
  have A : ContMDiff STModel RModel ∞ (radialA P∘r) := AA.contMDiff.comp R
  have Δ : ContMDiff STModel RModel ∞ (radialDelta P∘r) := DD.contMDiff.comp R
  have Dp (x:X) : 0<radialDelta P (r x) :=
    (kn_original_bl_exterior_positivity_and_radial_cap P (r x) 0 x.2.1.property le_rfl zero_le_one).2.1
  have Ap (x:X) : 0<radialA P (r x) := by
    have r0 := (kn_original_bl_exterior_positivity_and_radial_cap P (r x) 0 x.2.1.property le_rfl zero_le_one).1
    unfold radialA
    positivity
  have old : ContMDiff STModel RModel ∞ (fun x:X=>horizonShift P (r x) (s x)) := by
    intro x
    have one : actualSphereSquare x.2.2.val=1 := by
      simpa only [actualSphereSquare,spatialDot,Fin.sum_univ_three,←pow_two] using x.2.2.property
    have s0 : 0≤s x:=by unfold s actualAxisSquare;positivity
    have s1 : s x≤1 := by unfold s actualAxisSquare;unfold actualSphereSquare at one;nlinarith only [one,sq_nonneg (x.2.2.val 2)]
    obtain ⟨r0,_,_,H,_⟩:=kn_original_bl_exterior_positivity_and_radial_cap P (r x) (s x) x.2.1.property s0 s1
    exact (actualMixedKNObserverAngularSpeed_contDiffAt P (r x) (s x) ((pow_pos r0 4).trans_le H).ne').contMDiffAt.comp x
      ((R.prodMk_space Cs).contMDiffAt)
  have inv (y:ℝ) (h:y≠0) : ContMDiffAt RModel RModel ∞ (fun t:ℝ=>t⁻¹) y := by
    apply ContDiffAt.contMDiffAt
    rw [show (fun t:ℝ=>t⁻¹)=((fun _:ℝ=>(1:ℝ))/(id:ℝ→ℝ)) by
      funext t
      exact (one_div t).symm]
    exact contDiffAt_const.div contDiffAt_id h
  have invA : ContMDiff STModel RModel ∞ (fun x:X=>(radialA P (r x))⁻¹) :=
    fun x=>(inv _ (Ap x).ne').comp x A.contMDiffAt
  have invD : ContMDiff STModel RModel ∞ (fun x:X=>(radialDelta P (r x))⁻¹) :=
    fun x=>(inv _ (Dp x).ne').comp x Δ.contMDiffAt
  have RA : ContMDiff STModel RModel ∞ (fun x:X=>radialA P (r x)/radialDelta P (r x)) := by
    rw [show (fun x:X=>radialA P (r x)/radialDelta P (r x)) =
      (radialA P∘r)*(fun x:X=>(radialDelta P (r x))⁻¹) by
      funext x
      exact div_eq_mul_inv _ _]
    exact A.mul invD
  have new : ContMDiff STModel RModel ∞ (fun x:X=>P.spin/radialA P (r x)+P.spin/radialDelta P (r x)) := by
    rw [show (fun x:X=>P.spin/radialA P (r x)+P.spin/radialDelta P (r x)) =
      (fun _:X=>P.spin)*(fun x:X=>(radialA P (r x))⁻¹) +
      (fun _:X=>P.spin)*(fun x:X=>(radialDelta P (r x))⁻¹) by
      funext x
      simp only [Pi.mul_apply,Pi.add_apply,div_eq_mul_inv]]
    exact (contMDiff_const.mul invA).add (contMDiff_const.mul invD)
  have aT : ContMDiff STModel RModel ∞ (knActualOnlyIngoingBLObserverTime P ρ) :=
    contMDiff_const.add (Cχ.mul RA)
  have aR : ContMDiff STModel RModel ∞ (knActualOnlyIngoingBLObserverRadial P ρ) :=
    Cχ.neg
  have aS : ContMDiff STModel RModel ∞ (knActualOnlyIngoingBLObserverAxial P ρ) :=
    ((contMDiff_const.sub Cχ).mul old).add (Cχ.mul new)
  exact kn_actual_original_BL_smooth_rows_have_one_continuous_observer P
    (knActualOnlyIngoingBLObserverTime P ρ) (knActualOnlyIngoingBLObserverRadial P ρ)
    (knActualOnlyIngoingBLObserverAxial P ρ) aT aR aS

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_BL_true_only_ingoing_observer_exists_continuously
