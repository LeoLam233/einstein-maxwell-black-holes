import TOD2_REALIZATION_MP_ACTUAL_SIGNED_PRODUCT_NATIVE_CONE_AND_ROOT_R8
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_TRUE_KILLING_RADIAL_CLOCK_PRICE_R3
import TOD2_REALIZATION_ACTUAL_SAME_FUTURE_CAUSAL_PAIRING_NONPOSITIVE

/-! Actual causal arcs in one genuine MP ingoing attachment preserve
the original nonpositive side, including arcs that start exactly
at the degenerate horizon. A root contact at a piece junction is
handled by strict quantitative clock/radius comparison. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue ConverseCut
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "E" => SpaceTimeModel
local notation "W" => KNModelVelocity
variable {k:ℕ}

theorem mp_actual_original_ingoing_native_arc_preserves_actual_root_side
    (P:MPCenters k) (i:Fin k) (C ρ:ℝ) (C0:0<C)
    (H:∀(r:ℝ) (n:KNUnitDirection),|r|<ρ→
      let x:=(r,n.val)
      let W₀:W:=((C,-1),0)
      0<P.mpSignedCollarDenominator i x∧
      P.mpActualSignedNativeMetric i 1 x W₀ W₀<0∧
      P.mpActualSignedNativeMetric i 1 x W₀ ((1,0),0)<0∧
      0<P.mpActualSignedRadialKernelCoefficient i 1 C x)
    (rate:∀(r:ℝ) (n:Spatial) (v:W),|r|<ρ→
      P.mpSignedCollarDenominator i (r,n)≠0→
      0<v.1.1-C*v.1.2→P.mpActualSignedNativeMetric i 1 (r,n) v ((1,0),0)≤0→
      v.1.2≤(2/(P.mass i)^2)*|r| * (v.1.1-C*v.1.2)) :
    let U:=knSignedOpenRadial (-ρ) ρ
    let X:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let g:=mpActualSignedProductMetric U P i 1
    let v:=mpActualNativeSignedObserver (-ρ) ρ 1 C (by norm_num)
    ∀ (γ:ℝ→X) (a b:ℝ),a≤b→ContinuousOn γ (Icc a b)→
      (∀s∈Ioo a b,MDifferentiableAt RModel STModel γ s∧FutureCausal g v (γ s) (velocity γ s))→
      ((γ a).2.1.val≤0→(γ b).2.1.val≤0)∧((γ a).2.1.val<0→(γ b).2.1.val<0) := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let g:=mpActualSignedProductMetric U P i 1
  let v:=mpActualNativeSignedObserver (-ρ) ρ 1 C (by norm_num)
  let T:=mpActualNativeStationaryGenerator U
  change ∀ (γ:ℝ→X) (a b:ℝ),a≤b→ContinuousOn γ (Icc a b)→
      (∀s∈Ioo a b,MDifferentiableAt RModel STModel γ s∧FutureCausal g v (γ s) (velocity γ s))→_
  intro γ a b ab Q S
  let r:=fun t:ℝ=>(γ t).2.1.val
  let q:=fun t:ℝ=>(γ t).1
  let J:=fun t:ℝ=>knActualNativeOpenVelocity U (γ t) (velocity γ t)
  let t:=fun s:ℝ=>q s-C*r s
  let dt:=fun s:ℝ=>(J s).1.1-C*(J s).1.2
  let dr:=fun s:ℝ=>(J s).1.2
  have Rc : ContinuousOn r (Icc a b):=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).comp_continuousOn Q
  have Tc : ContinuousOn t (Icc a b):=
    (continuous_fst.comp_continuousOn Q).sub (continuousOn_const.mul Rc)
  have d (i:Fin 5) (s:ℝ) (I:s∈Ioo a b) :
      HasDerivAt (knGenuineProductObservations U i∘γ)
        (knActualNativeObservable (J s).1.1 (J s).1.2 (J s).2 i) s := by
    have F : MDifferentiableAt STModel RModel (knGenuineProductObservations U i) (γ s):=
      (kn_actual_open_product_observations_smooth_in_same_atlas U i).contMDiffAt.mdifferentiableAt (by simp)
    exact (kn_actual_full_open_velocity_reads_same_observations U (γ s) (velocity γ s) i).symm ▸
      actual_manifold_observable_along_same_piece_has_chart_derivative γ (knGenuineProductObservations U i)
        s (S s I).1 F
  have Dr (s:ℝ) (I:s∈Ioo a b):HasDerivAt r (dr s) s:=d 1 s I
  have Dt (s:ℝ) (I:s∈Ioo a b):HasDerivAt t (dt s) s:=(d 0 s I).sub ((Dr s I).const_mul C)
  have orient:=P.mp_actual_signed_product_same_Lorentz_field_has_original_future_cone i 1 C ρ (by norm_num) C0 H
  have Tslot:=(mp_actual_native_T_is_continuous_and_has_same_true_time_column U).2
  have Price (s:ℝ) (I:s∈Ioo a b):dr s≤(2/(P.mass i)^2)*|r s| * dt s := by
    let x:=γ s
    let n:=x.2.2
    let u:=velocity γ s
    have F:FutureCausal g v x u:=(S s I).2
    have v0 : u≠0 := by
      intro hu
      have N:=F.2
      have Z:g x (0:TVec x) (v x)=0 := by
        let Q:E→L[ℝ]E→L[ℝ]ℝ:=g x
        change Q 0 (v x)=0
        exact congrArg (fun f:E→L[ℝ]ℝ=>f (v x)) Q.map_zero
      rw [hu,Z] at N
      exact (lt_irrefl (0:ℝ)) N
    have A:=orient.2.2 x
    have dt0 : 0<dt s := by
      have P0 := (A.2.2.1 u v0 F.1).mp F.2
      change 0<(J s).1.1-(1*C)*(J s).1.2 at P0
      simpa only [dt,one_mul] using P0
    have G (u w:TVec x) : g x u w=P.mpActualSignedNativeMetric i 1 (r s,n.val)
        (knActualNativeOpenVelocity U x u) (knActualNativeOpenVelocity U x w):=
      (mp_actual_signed_product_two_fields_are_same_true_tangent_words U P i 1 x u w).1
    have Tw : g x (T x) (T x)≤0 := by
      rw [G,Tslot x]
      rw [P.mp_actual_ingoing_native_original_Killing_pairing]
      simpa only [mul_one,mul_zero,sub_zero,add_zero] using
        neg_nonpos.mpr (sq_nonneg ((r s)/P.mpSignedCollarDenominator i (r s,n.val)))
    obtain ⟨J₀,e⟩:=orient.1 x
    have symm : g x (T x) (v x)=g x (v x) (T x) := by
      rw [e,e]
      simp only [mul_comm]
    have Pp : g x u (T x)≤0 :=
      actual_same_Lorentz_future_causal_pairing_is_nonpositive (g x) J₀ e (v x) u (T x)
        A.1 F.1 F.2 Tw (symm ▸ A.2.1)
    rw [G,Tslot x] at Pp
    have R : |r s|<ρ := abs_lt.mpr x.2.1.property
    exact rate (r s) n.val (J s) R (H (r s) n R).1.ne' dt0 Pp
  exact ⟨actual_root_forward_nonpositive_from_physical_clock r t dr dt a b _ ab Rc Tc Dr Dt Price,
    actual_root_forward_strict_negative_from_physical_clock r t dr dt a b _ ab Rc Tc Dr Dt Price⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_ingoing_native_arc_preserves_actual_root_side
