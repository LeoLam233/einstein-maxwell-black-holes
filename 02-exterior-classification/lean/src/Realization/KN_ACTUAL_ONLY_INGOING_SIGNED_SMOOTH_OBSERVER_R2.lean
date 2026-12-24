import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_CUTOFF_AND_SMOOTH_ANGULAR
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_ANY_SMOOTH_OBSERVER_ROWS_R2

/-! A single smooth observer in the actual ingoing chart,
including the full physical round horizon and both poles. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
local notation "E" => SpaceTimeModel

def knActualOnlyIngoingSignedRadial (P:Parameters) (lo hi ρ:ℝ)
    (x:KNSignedCollarCarrier lo hi) : ℝ :=
  -(knActualOnlyIngoingBump P ρ x.2.1.val)

def knActualOnlyIngoingSignedAxial (P:Parameters) (lo hi ρ:ℝ)
    (x:KNSignedCollarCarrier lo hi) : ℝ :=
  let r:=x.2.1.val
  let χ:=knActualOnlyIngoingBump P ρ r
  (1-χ)*horizonShift P r (actualAxisSquare x.2.2.val)+χ*(P.spin/radialA P r)

theorem kn_actual_original_only_ingoing_signed_observer_exists_continuously
    (P:Parameters) (lo hi ρ:ℝ) (lo0:0≤lo) (hρ:0<ρ)
    (B:∀r∈Ioo lo hi,radialDelta P r≤radialA P r/2) :
    let X:=KNSignedCollarCarrier lo hi
    let _ : ChartedSpace KNFourProductModel X:=knActualSignedProductCharts lo hi
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct (knSignedOpenRadial lo hi)):=
      knActualCarrierCharts (knSignedOpenRadial lo hi)
    let _ : ChartedSpace E (KNTrueOpenProduct (knSignedOpenRadial lo hi)):=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    ∃V:(x:X)→TVec x,ContinuousDirection V∧∀x:X,
      knActualNativeOpenVelocity (knSignedOpenRadial lo hi) x (V x)=
        ((1,knActualOnlyIngoingSignedRadial P lo hi ρ x),
          fun j=>knActualOnlyIngoingSignedAxial P lo hi ρ x*actualAxisTangent x.2.2.val j) := by
  intro X
  let U:=knSignedOpenRadial lo hi
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let r:=fun x:X=>x.2.1.val
  let χ:=fun x:X=>knActualOnlyIngoingBump P ρ (r x)
  let s:=fun x:X=>actualAxisSquare x.2.2.val
  have obs (j:Fin 5) : ContMDiff STModel RModel ∞
      (knGenuineProductObservations U j) := kn_actual_open_product_observations_smooth_in_same_atlas U j
  have R : ContMDiff STModel RModel ∞ r:=obs 1
  have Cs : ContMDiff STModel RModel ∞ s := by
    have N (j:Ix3) : ContMDiff STModel RModel ∞ (fun x:X=>x.2.2.val j):=obs j.succ.succ
    change ContMDiff STModel RModel ∞ (fun x:X=>(x.2.2.val 0)^2+(x.2.2.val 1)^2)
    simp only [pow_two]
    exact ((N 0).mul (N 0)).add ((N 1).mul (N 1))
  have Cχ : ContMDiff STModel RModel ∞ χ :=
    ((kn_actual_only_ingoing_bump_smooth_and_exact_plateaux P ρ hρ).1.contMDiff).comp R
  have rp (x:X) : 0<r x:=lo0.trans_lt x.2.1.property.1
  have old : ContMDiff STModel RModel ∞ (fun x:X=>horizonShift P (r x) (s x)) := by
    intro x
    have one : actualSphereSquare x.2.2.val=1 := by
      simpa only [actualSphereSquare,spatialDot,Fin.sum_univ_three,←pow_two] using x.2.2.property
    have s0 : 0≤s x:=by unfold s actualAxisSquare;positivity
    have s1 : s x≤1 := by
      unfold s actualAxisSquare
      unfold actualSphereSquare at one
      nlinarith only [one,sq_nonneg (x.2.2.val 2)]
    have H:=kn_actual_only_ingoing_old_azimuth_den_positive_on_same_band P (r x) (s x)
      (rp x) s0 s1 (B _ x.2.1.property)
    exact (kn_actual_only_ingoing_horizon_shift_smooth_at_nonzero P (r x) (s x) H.ne').contMDiffAt.comp x
      (R.prodMk_space Cs).contMDiffAt
  have A₀ : ContDiff ℝ ∞ (radialA P) := by unfold radialA;fun_prop
  have A : ContMDiff STModel RModel ∞ (radialA P∘r) := A₀.contMDiff.comp R
  have Ap (x:X) : 0<radialA P (r x) := by
    have hr:=rp x
    unfold radialA
    positivity
  have invA : ContMDiff STModel RModel ∞ (fun x:X=>(radialA P (r x))⁻¹) :=
    fun x=>(kn_actual_only_ingoing_ratio_smooth_at_nonzero _ (Ap x).ne').comp x A.contMDiffAt
  have new : ContMDiff STModel RModel ∞ (fun x:X=>P.spin/radialA P (r x)) := by
    simp only [div_eq_mul_inv]
    exact contMDiff_const.mul invA
  have AR : ContMDiff STModel RModel ∞ (knActualOnlyIngoingSignedRadial P lo hi ρ):=Cχ.neg
  have AS : ContMDiff STModel RModel ∞ (knActualOnlyIngoingSignedAxial P lo hi ρ):=
    ((contMDiff_const.sub Cχ).mul old).add (Cχ.mul new)
  exact kn_actual_original_signed_band_smooth_rows_have_one_continuous_observer lo hi
    (fun _=>1) (knActualOnlyIngoingSignedRadial P lo hi ρ)
    (knActualOnlyIngoingSignedAxial P lo hi ρ) contMDiff_const AR AS

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_only_ingoing_signed_observer_exists_continuously
