import TOD2_REALIZATION_MP_ACTUAL_SIGNED_NATIVE_WHOLE_TRUE_ELECTROVAC_R6
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_PRODUCT_NATIVE_CONE_AND_ROOT_R8

/-! Each originally marked puncture has a genuine uniform signed
smooth electrovac collar with one continuous future observer.
The Lorentz metric, signed Maxwell field, stationary generator
and physical one-way root read all refer to the same native chart. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_each_original_puncture_same_signed_root_is_smooth_true_electrovac
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (eps:ε^2=1) :
    ∃ C > 0, ∃ δ > 0, ∀ ρ ∈ Ioo (0:ℝ) δ,
      let U:=knSignedOpenRadial (-ρ) ρ
      let X:=KNTrueOpenProduct U
      let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
      let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
      let g:=mpActualSignedProductMetric U P i ε
      let F:=mpActualSignedProductFaraday U P i ε
      let v:=mpActualNativeSignedObserver (-ρ) ρ ε C eps
      let T:=mpActualNativeStationaryGenerator U
      LorentzSignature g∧SmoothTwoTensor g∧SmoothTwoTensor F∧PhysicalEquations g F∧
      ContinuousDirection v∧(∀x:X,g x (v x) (v x)<0 ∧ g x (v x) (T x)<0 ∧
        (x.2.1.val=0→∀u:TVec x,FutureTimelike g v x u→ε*(knActualNativeOpenVelocity U x u).1.2<0)) := by
  obtain ⟨C,Cp,δ,δp,R⟩:=P.mp_actual_original_uniform_signed_radius_clock_observer_and_same_T i ε eps
  refine ⟨C,Cp,δ,δp,fun ρ ρp=>?_⟩
  let U:=knSignedOpenRadial (-ρ) ρ
  let X:=KNTrueOpenProduct U
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let g:=mpActualSignedProductMetric U P i ε
  let F:=mpActualSignedProductFaraday U P i ε
  let v:=mpActualNativeSignedObserver (-ρ) ρ ε C eps
  let T:=mpActualNativeStationaryGenerator U
  change LorentzSignature g∧SmoothTwoTensor g∧SmoothTwoTensor F∧PhysicalEquations g F∧
    ContinuousDirection v∧(∀x:X,g x (v x) (v x)<0 ∧ g x (v x) (T x)<0 ∧
      (x.2.1.val=0→∀u:TVec x,FutureTimelike g v x u→ε*(knActualNativeOpenVelocity U x u).1.2<0))
  have H := P.mp_actual_signed_product_same_Lorentz_field_has_original_future_cone i ε C ρ eps Cp
    (fun r n I=>(R r n (I.trans ρp.2)).2)
  have M := P.mp_actual_signed_whole_native_product_is_same_physical_electrovac i ε ρ eps ρp.1
    (fun r n I=>let e:=R r n (I.trans ρp.2);⟨e.1,e.2.1⟩) H.1
  exact ⟨H.1,M.1,M.2.1,M.2.2,H.2.1,fun x=>let K:=H.2.2 x;⟨K.1,K.2.1,K.2.2.2⟩⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_each_original_puncture_same_signed_root_is_smooth_true_electrovac
