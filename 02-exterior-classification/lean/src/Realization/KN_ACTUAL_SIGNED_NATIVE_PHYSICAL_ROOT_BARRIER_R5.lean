import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_OBSERVER_CONE
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_CAUSAL_ARC_NO_WRONG_CROSSING_R5

/-! Root-side preservation for a true causal curve in the actual
signed KN manifold. Its time/radius derivatives are the genuine
differentials of the same chart's two physical observables. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel

theorem kn_actual_same_native_causal_arc_preserves_both_strict_root_sides
    (P:Parameters) (lo hi ε:ℝ) (eps:ε^2=1) (lo0:0≤lo)
    (near:3*P.M/4≤lo) (far:hi≤outer P+1)
    (B:∀r∈Ioo lo hi,-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let U:=knSignedOpenRadial lo hi
    let X:=KNSignedCollarCarrier lo hi
    let _ : ChartedSpace KNFourProductModel X:=knActualSignedProductCharts lo hi
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let g:=knActualNativeSignedMetric P U ε
    let V:=knActualNativeSignedObserver P lo hi ε eps
    ∀ (γ:ℝ→X) (a b:ℝ),a≤b→ContinuousOn γ (Icc a b)→
      (∀s∈Ioo a b,MDifferentiableAt RModel STModel γ s∧FutureCausal g V (γ s) (velocity γ s))→
      (ε*((γ a).2.1.val-outer P)≤0→ε*((γ b).2.1.val-outer P)≤0)∧
      (ε*((γ a).2.1.val-outer P)<0→ε*((γ b).2.1.val-outer P)<0) := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualSignedProductCharts lo hi
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let g:=knActualNativeSignedMetric P U ε
  let V:=knActualNativeSignedObserver P lo hi ε eps
  change ∀ (γ:ℝ→X) (a b:ℝ),a≤b→ContinuousOn γ (Icc a b)→
      (∀s∈Ioo a b,MDifferentiableAt RModel STModel γ s∧FutureCausal g V (γ s) (velocity γ s))→_
  intro γ a b ab C T
  let r:=fun t:ℝ=>(γ t).2.1.val
  let w:=fun t:ℝ=>(γ t).1
  let n:=fun t:ℝ=>(γ t).2.2.val
  let J:=fun t:ℝ=>knActualNativeOpenVelocity U (γ t) (velocity γ t)
  have rc : Continuous (fun x:X=>x.2.1.val):=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have wc : Continuous (fun x:X=>x.1):=continuous_fst
  have D (i:Fin 5) (s:ℝ) (S:s∈Ioo a b) :
      HasDerivAt (knGenuineProductObservations U i∘γ)
        (knActualNativeObservable (J s).1.1 (J s).1.2 (J s).2 i) s := by
    have F : MDifferentiableAt STModel RModel (knGenuineProductObservations U i) (γ s):=
      (kn_actual_open_product_observations_smooth_in_same_atlas U i).contMDiffAt.mdifferentiableAt (by simp)
    exact (kn_actual_full_open_velocity_reads_same_observations U (γ s) (velocity γ s) i).symm ▸
      actual_manifold_observable_along_same_piece_has_chart_derivative γ (knGenuineProductObservations U i) s
        (T s S).1 F
  have NN (s:ℝ) : n s 0^2+n s 1^2=1-n s 2^2 := by
    have Q : spatialDot (n s) (n s)=1:=(γ s).2.2.property
    unfold spatialDot at Q
    rw [Fin.sum_univ_three] at Q
    nlinarith only [Q]
  have F₀ (s:ℝ) (S:s∈Ioo a b):0<(J s).1.1-ε*(J s).1.2 := by
    have h := (T s S).2
    have V0 : velocity γ s≠0 := by
      intro Z
      have N:=h.2
      have N0 : g (γ s) (0:TVec (γ s)) (V (γ s))=0 := by
        let B:E→L[ℝ]E→L[ℝ]ℝ:=g (γ s)
        change B 0 (V (γ s))=0
        exact congrArg (fun L:E→L[ℝ]ℝ=>L (V (γ s))) B.map_zero
      rw [Z,N0] at N
      exact (lt_irrefl (0:ℝ)) N
    have F := (kn_actual_native_signed_observer_has_true_smooth_velocity_and_cone
      P lo hi ε eps lo0 B).2.2 (γ s)
    exact (F.2.2 (velocity γ s) V0 h.1).mp h.2
  apply kn_actual_signed_collar_arc_preserves_root_side P ε eps a b ab r w n J
    (rc.comp_continuousOn C) (wc.comp_continuousOn C) (D 1) (D 0)
    (fun s _=>⟨near.trans_lt (γ s).2.1.property.1,(γ s).2.1.property.2.le.trans far⟩)
    (fun s _=>NN s) F₀
  intro s S
  have eq := (kn_actual_native_signed_metric_and_Faraday_exact_same_genuine_columns P U ε 0 0
    (γ s) (velocity γ s) (velocity γ s)).1
  have Q := (kn_actual_bundled_whole_sphere_metrics_read_exactly (radialA P (r s)) P.spin
    (radialDelta P (r s)) ε (n s) (J s) (J s)).2
  exact (eq.trans Q) ▸ (T s S).2.1

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_native_causal_arc_preserves_both_strict_root_sides
