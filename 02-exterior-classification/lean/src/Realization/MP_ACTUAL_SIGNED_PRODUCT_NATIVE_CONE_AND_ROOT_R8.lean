import TOD2_REALIZATION_MP_ACTUAL_SIGNED_OBSERVER_TRUE_KERNEL_LORENTZ_R8
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_PRODUCT_OBSERVER_TRUE_VELOCITY
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_NATIVE_STATIONARY_GENERATOR_R3
import TOD2_REALIZATION_MP_ACTUAL_BUNDLED_SIGNED_FIELDS_ON_TRUE_PRODUCT_R4

/-! Real cone and root orientation on the native MP product.
This consumes the original actual time, radial and angular
listed observables; no replacement Lorentz metric occurs. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation "E" => SpaceTimeModel
local notation "W" => KNModelVelocity
variable {k:ℕ}

theorem mp_actual_signed_product_same_Lorentz_field_has_original_future_cone
    (P:MPCenters k) (i:Fin k) (ε C ρ:ℝ) (eps:ε^2=1) (C0:0<C)
    (H:∀(r:ℝ) (n:KNUnitDirection),|r|<ρ→
      let x:=(r,n.val)
      let W₀:W:=((C,-ε),0)
      0<P.mpSignedCollarDenominator i x∧
      P.mpActualSignedNativeMetric i ε x W₀ W₀<0∧
      P.mpActualSignedNativeMetric i ε x W₀ ((1,0),0)<0∧
      0<P.mpActualSignedRadialKernelCoefficient i ε C x) :
    let U:=knSignedOpenRadial (-ρ) ρ
    let X:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let g:=mpActualSignedProductMetric U P i ε
    let v:=mpActualNativeSignedObserver (-ρ) ρ ε C eps
    let T:=mpActualNativeStationaryGenerator U
    LorentzSignature g∧ContinuousDirection v∧
      ∀x:X,g x (v x) (v x)<0∧g x (v x) (T x)<0∧
        (∀u:TVec x,u≠0→g x u u≤0→
          (g x u (v x)<0↔0<mpActualSignedNativeClock ε C (knActualNativeOpenVelocity U x u)))∧
        (x.2.1.val=0→∀u:TVec x,FutureTimelike g v x u→
          ε*(knActualNativeOpenVelocity U x u).1.2<0) := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let g:=mpActualSignedProductMetric U P i ε
  let v:=mpActualNativeSignedObserver (-ρ) ρ ε C eps
  let T:=mpActualNativeStationaryGenerator U
  change LorentzSignature g∧ContinuousDirection v∧_
  obtain ⟨vC,vslots⟩:=mp_actual_native_signed_observer_actual_continuous_and_exact (-ρ) ρ ε C eps
  have Tslots:=(mp_actual_native_T_is_continuous_and_has_same_true_time_column U).2
  have step (x:X) :
      (∃A:E≃L[ℝ]E,∀a b,g x a b= -(A a 0*A b 0)+∑j:Ix3,A a j.succ*A b j.succ) ∧
      g x (v x) (v x)<0∧g x (v x) (T x)<0∧
      (∀u:TVec x,u≠0→g x u u≤0→
        (g x u (v x)<0↔0<mpActualSignedNativeClock ε C (knActualNativeOpenVelocity U x u)))∧
      (x.2.1.val=0→∀u:TVec x,FutureTimelike g v x u→
        ε*(knActualNativeOpenVelocity U x u).1.2<0) := by
    let p:=(x.2.1.val,x.2.2.val)
    let J:=knActualNativeOpenVelocity U x
    obtain ⟨D,N,M,R⟩:=H x.2.1.val x.2.2 (abs_lt.mpr x.2.1.property)
    have read (a b:TVec x):g x a b=P.mpActualSignedNativeMetric i ε p (J a) (J b):=
      (mp_actual_signed_product_two_fields_are_same_true_tangent_words U P i ε x a b).1
    have vN : g x (v x) (v x)<0 := by rw [read,vslots];exact N
    have vM : g x (v x) (T x)<0 := by rw [read,vslots,Tslots];exact M
    have Z := P.mp_actual_signed_true_clock_kernel_positive_and_future_cone i ε C eps C0 p D.ne' R
      (g x) J (kn_actual_original_native_open_velocity_injective_on_its_true_tangent U x)
      read (v x) (vslots x) vN
    refine ⟨Z.1,vN,vM,Z.2.2,?_⟩
    intro rx u Fu
    have Tr : J (T x)=(((1,0),0):W) := Tslots x
    have nullT : g x (T x) (T x)=0 := by
      rw [read,Tr]
      change P.mpActualSignedNativeMetric i ε (x.2.1.val,x.2.2.val) ((1,0),0) ((1,0),0)=0
      rw [rx]
      obtain ⟨H,_,_,_⟩:=P.mpSignedCollar_real_horizon_coefficients i ε x.2.2.val (P.mass_pos i).ne'
      simp [mpActualSignedNativeMetric,mpSignedActualRadialTime,H,spatialDot]
    have T0:T x≠0 := by
      intro h
      rw [h,map_zero] at Tr
      have z:=congrArg (fun w:W=>w.1.1) Tr
      norm_num at z
    have u0:u≠0 := by
      intro h
      have U0:=Fu.1
      rw [h,map_zero] at U0
      exact (lt_irrefl (0:ℝ)) U0
    let l:=(mpActualSignedNativeClock ε C).comp J
    have Lroot : l (T x)=1 := by
      change mpActualSignedNativeClock ε C (J (T x))=1
      rw [Tr]
      simp [mpActualSignedNativeClock,knActualVelocityTime,knActualVelocityRadius,smul_eq_mul]
    have Lu : 0<l u := (Z.2.2 u u0 Fu.1.le).mp Fu.2
    have S (a b:TVec x):g x a b=g x b a := by
      rw [read,read]
      unfold mpActualSignedNativeMetric mpSignedActualRadialTime spatialDot
      simp only [Fin.sum_univ_three]
      ring
    have pos (w:TVec x) (h:l w=0) (w0:w≠0):0<g x w w := Z.2.1 w h w0
    have Pclock := (actual_clock_positive_kernel_and_nondual_negative_line_are_lorentz
      (g x) l u Fu.1 Lu S pos).2
    have hT : 0<l (T x):=(show 0<(1:ℝ) from zero_lt_one).trans_eq Lroot.symm
    have negT : g x (T x) u<0:=(Pclock (T x) T0 nullT.le).mpr hT
    have Tj : ε*g x (T x) u=(J u).1.2 := by
      rw [read,Tr]
      change ε*P.mpActualSignedNativeMetric i ε (x.2.1.val,x.2.2.val) ((1,0),0) (J u)=_
      rw [rx]
      have H := P.mp_actual_original_signed_root_raises_dr_to_the_same_Killing_generator i ε eps x.2.2.val (J u)
      unfold mpActualSignedNativeMetric mpSignedActualRadialTime spatialDot at H ⊢
      simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,mul_zero,mul_one] at H ⊢
      linear_combination H
    have eps' : ε*ε=1:=by simpa only [pow_two] using eps
    rw [←Tj,←mul_assoc,eps',one_mul]
    exact negT
  exact ⟨fun x=>(step x).1,vC,fun x=>(step x).2⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_signed_product_same_Lorentz_field_has_original_future_cone
