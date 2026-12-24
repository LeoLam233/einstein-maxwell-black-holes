import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_OBSERVER_SAME_OVERLAP_R4
import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_BL_FUTURE
import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_ONLY_INGOING_NATIVE_ATLAS
import TOD2_REALIZATION_KN_ACTUAL_GLUED_WHOLE_ORIGINAL_PHYSICAL_ELECTROVAC_R7

/-! A physical check of the full ingoing cone after blending,
with no interpolation through the true root. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
local notation "E" => SpaceTimeModel

theorem kn_actual_single_ingoing_observers_same_true_overlap_and_future
    (P:Parameters) (lo hi ρ:ℝ) (ρ0:0<ρ) (lo0:0≤lo)
    (hl:lo<outer P) (hh:outer P<hi) (cap:outer P+2*ρ≤hi)
    (B:∀r∈Ioo lo hi,-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let U:=knSignedOpenRadial lo hi
    let e:=knOriginalSphericalCollarTransition P 1 lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let g:=knActualNativeBLMetric P
    let q:=knActualNativeSignedMetric P U 1
    let O:=knActualNativeBLObserver P
    let N:=knActualNativeSignedObserver P lo hi 1 (by norm_num)
    ∃(V:(x:X)→TVec x) (W:(x:K)→TVec x),
      ContinuousDirection V∧ContinuousDirection W∧
      (∀x∈e.source,mfderiv STModel STModel e x (W x)=V (e x))∧
      (∀x,g x (V x) (V x)<0)∧(∀x,q x (W x) (W x)<0)∧
      (∀x u,FutureCausal g V x u↔FutureCausal g O x u)∧
      (∀x u,FutureCausal q W x u↔FutureCausal q N x u) := by
  intro X K U e
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let g:=knActualNativeBLMetric P
  let q:=knActualNativeSignedMetric P U 1
  let O:=knActualNativeBLObserver P
  let N:=knActualNativeSignedObserver P lo hi 1 (by norm_num)
  obtain ⟨V,VC,VR⟩:=kn_actual_original_BL_true_only_ingoing_observer_exists_continuously P ρ ρ0
  obtain ⟨W,WC,WR⟩:=kn_actual_original_only_ingoing_signed_observer_exists_continuously
    P lo hi ρ lo0 ρ0 (fun r R=>(B r R).2)
  obtain ⟨V0,VP⟩:=kn_actual_single_ingoing_BL_observer_same_old_future_on_whole_native_exterior
    P lo hi ρ ρ0 lo0 hl hh cap B V VR
  have j (x:K) (hx:x∈e.source) : mfderiv STModel STModel e x (W x)=V (e x) :=
    kn_actual_original_only_ingoing_observer_same_overlap_differential P lo hi ρ hl hh x hx
      (W x) (V (e x)) (WR x) (VR (e x))
  have n := kn_actual_native_signed_observer_has_true_smooth_velocity_and_cone P lo hi 1
    (by norm_num) lo0 B
  have closed (x:K) (hx:x∉e.source) : W x=N x := by
    have r : x.2.1.val≤outer P:=not_lt.mp hx
    have b : knActualOnlyIngoingBump P ρ x.2.1.val=1 :=
      (kn_actual_only_ingoing_bump_smooth_and_exact_plateaux P ρ ρ0).2.2.1 _
        (r.trans (le_add_of_nonneg_right (by positivity)))
    apply kn_actual_original_native_open_velocity_injective_on_its_true_tangent U x
    rw [WR x,(n.2.2 x).1]
    unfold knActualOnlyIngoingSignedRadial knActualOnlyIngoingSignedAxial knNativeRegularSignedObserver
    dsimp only
    simp only [b,sub_self,zero_mul,zero_add,one_mul]
  have openQ (x:K) (hx:x∈e.source) :
      q x (W x) (W x)<0∧∀u:TVec x,FutureCausal q W x u↔FutureCausal q N x u := by
    let J:=mfderiv STModel STModel e x
    let y:=e x
    have R (u v:TVec x):g y (J u) (J v)=q x u v :=
      (kn_actual_native_signed_and_BL_two_fields_pull_exactly_on_original_overlap
        P 1 lo hi 0 0 hl hh (by norm_num) x hx u v).1
    have Eq:J (W x)=V y:=j x hx
    have AO := kn_actual_original_native_BL_exterior_is_globally_hyperbolic P
    obtain ⟨A,G⟩:=AO.2.1 y
    have Nf:FutureTimelike g O y (J (N x)) :=
      kn_actual_native_signed_observer_points_into_same_BL_future_on_whole_overlap
        P lo hi 1 (by norm_num) lo0 hl hh B x hx
    have S:=actual_lorentz_same_future_observers_can_be_interpolated
      (g y) A G (O y) (J (N x)) (AO.2.2.2.1 y) Nf.1 Nf.2 1 zero_le_one le_rfl
    have Vc (u:TVec x):FutureCausal q W x u↔FutureCausal g V y (J u) := by
      unfold FutureCausal
      rw [←Eq,R,R]
    have Nc (u:TVec x):FutureCausal q N x u↔FutureCausal g O y (J u) := by
      have E₁ : ((1-(1:ℝ)) • (O y:E)+(1:ℝ) • (J (N x):E))=(J (N x):E) := by
        rw [sub_self,zero_smul,one_smul,zero_add]
      have K (z:E) (h₀:z≠0) (h₁:g y z z≤0) : g y z (J (N x))<0↔g y z (O y)<0 := by
        have R := S.2 z h₀ h₁
        have E₂ := congrArg (fun v:E=>g y z v) E₁
        exact ⟨fun h₀=>R.mp (E₂.trans_lt h₀),fun h₀=>E₂.symm.trans_lt (R.mpr h₀)⟩
      have not0 (v:E) (O₀:E) (V:g y v O₀<0) : v≠0 := by
        intro h
        rw [h] at V
        let B₀:E→L[ℝ]E→L[ℝ]ℝ:=g y
        have E₀ : B₀ 0 O₀=0 := congrArg (fun L:E→L[ℝ]ℝ=>L O₀) B₀.map_zero
        change B₀ 0 O₀<0 at V
        rw [E₀] at V
        exact (lt_irrefl (0:ℝ)) V
      constructor
      · intro H
        have h1 : g y (J u) (J u)≤0:=(R u u).trans_le H.1
        have h2 : g y (J u) (J (N x))<0:=(R u (N x)).trans_lt H.2
        exact ⟨h1,(K (J u) (not0 _ _ h2) h1).mp h2⟩
      · intro H
        have h2 := (K (J u) (not0 _ _ H.2) H.1).mpr H.2
        exact ⟨(R u u).symm.trans_le H.1,(R u (N x)).symm.trans_lt h2⟩
    refine ⟨?_,fun u=>(Vc u).trans ((VP y (J u)).trans (Nc u).symm)⟩
    have e0 := R (W x) (W x)
    rw [Eq] at e0
    exact e0 ▸ V0 y
  have Q (x:K) : q x (W x) (W x)<0∧∀u:TVec x,FutureCausal q W x u↔FutureCausal q N x u := by
    by_cases C:x∈e.source
    · exact openQ x C
    · have eq:=closed x C
      refine ⟨?_,fun u=>?_⟩
      · rw [eq]
        exact (n.2.2 x).2.1
      · unfold FutureCausal
        rw [eq]
  exact ⟨V,W,VC,WC,j,V0,fun x=>(Q x).1,VP,fun x=>(Q x).2⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_single_ingoing_observers_same_true_overlap_and_future
