import TOD2_REALIZATION_MP_ACTUAL_SIGNED_NATIVE_STATIONARY_GENERATOR_R3
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_PRODUCT_OBSERVER_TRUE_VELOCITY
import TOD2_REALIZATION_KN_ACTUAL_OUTER_NORMALIZED_GLOBAL_CUT_CLOCK_R2

/-! One signed MP observer remains native close to its actual
degenerate root, and changes to the same stationary generator
before the outer edge of the physical collar. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel

def originalMPNativeObserverBump (w r:ℝ) : ℝ := Real.smoothTransition (2-3*r/w)

theorem mp_actual_original_observer_bump_pays_both_true_plateaux (w:ℝ) (w0:0<w) :
    ContDiff ℝ ∞ (originalMPNativeObserverBump w)∧
    (∀r,0≤originalMPNativeObserverBump w r∧originalMPNativeObserverBump w r≤1)∧
    (∀r,r≤w/3 → originalMPNativeObserverBump w r=1)∧
    (∀r,2*w/3≤r → originalMPNativeObserverBump w r=0) := by
  refine ⟨Real.smoothTransition.contDiff.comp (by fun_prop),?_,?_,?_⟩
  · intro r
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro r h
    apply Real.smoothTransition.one_of_one_le
    have T:3*r/w≤1:=(div_le_iff₀ w0).mpr (by linarith only [h])
    linarith only [T]
  · intro r h
    apply Real.smoothTransition.zero_of_nonpos
    have T:2≤3*r/w:=(le_div_iff₀ w0).mpr (by linarith only [h])
    linarith only [T]

theorem actual_continuous_directions_are_closed_under_scalar_blend
    {X:Type*} [TopologicalSpace X] [ChartedSpace E X]
    (s:X→ℝ) (sC:Continuous s) (u v:(x:X)→TVec x)
    (U:ContinuousDirection u) (V:ContinuousDirection v) :
    ContinuousDirection (fun x=>(1-s x) • u x+s x • v x) := by
  intro p
  let e:=extChartAt STModel p
  have SF : ContinuousOn (s∘e.symm) e.target:=sC.comp_continuousOn (continuousOn_extChartAt_symm p)
  have C₀ : ContinuousOn (fun _:E=>(1:ℝ)) e.target:=continuousOn_const
  have L := ((C₀.sub SF).smul (U p)).add (SF.smul (V p))
  apply L.congr
  intro x _
  change (show E from mfderiv STModel STModel e (e.symm x)
    ((1-s (e.symm x)) • u (e.symm x)+s (e.symm x) • v (e.symm x)))=_
  rw [map_add,map_smul,map_smul]
  rfl

def originalMPNativeCollarBlendedObserver (w C:ℝ) :
    let X:=KNTrueOpenProduct (knSignedOpenRadial (-w) w)
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts (knSignedOpenRadial (-w) w)
     let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    (x:X)→TVec x := by
  let U:=knSignedOpenRadial (-w) w
  let X:=KNTrueOpenProduct U
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  change (x:X)→TVec x
  exact fun x=>(1-originalMPNativeObserverBump w x.2.1.val) • mpActualNativeStationaryGenerator U x+
    originalMPNativeObserverBump w x.2.1.val • mpActualNativeSignedObserver (-w) w 1 C (by norm_num) x

theorem mp_actual_native_blended_observer_has_same_continuity_and_true_rows
    (w C:ℝ) (w0:0<w) :
    let U:=knSignedOpenRadial (-w) w
    let X:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let V:=originalMPNativeCollarBlendedObserver w C
    ContinuousDirection V ∧
      ∀x:X,knActualNativeOpenVelocity U x (V x)=
        ((1+originalMPNativeObserverBump w x.2.1.val*(C-1),-originalMPNativeObserverBump w x.2.1.val),0) := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let V:=originalMPNativeCollarBlendedObserver w C
  change ContinuousDirection V ∧ _
  let s:=fun x:X=>originalMPNativeObserverBump w x.2.1.val
  let g:=mpActualNativeStationaryGenerator U
  let v:=mpActualNativeSignedObserver (-w) w 1 C (by norm_num)
  have S : Continuous s :=
    ((mp_actual_original_observer_bump_pays_both_true_plateaux w w0).1.continuous).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have G := mp_actual_native_T_is_continuous_and_has_same_true_time_column U
  have W := mp_actual_native_signed_observer_actual_continuous_and_exact (-w) w 1 C (by norm_num)
  refine ⟨actual_continuous_directions_are_closed_under_scalar_blend s S g v G.1 W.1,fun x=>?_⟩
  change (knActualNativeOpenVelocity U x) ((1-s x) • g x+s x • v x)=_
  rw [map_add,map_smul,map_smul,G.2 x,W.2 x]
  change (1-s x) • (((1,0),0):KNModelVelocity)+s x • (((C,-1),0):KNModelVelocity)=_
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change (1-s x)*1+s x*C=1+s x*(C-1)
    ring
  · change (1-s x)*0+s x*(-1)= -s x
    ring
  · change (1-s x) • (0:Spatial)+s x • 0=0
    rw [smul_zero,smul_zero,zero_add]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_observer_bump_pays_both_true_plateaux
#print axioms EMClassification.MPCenters.actual_continuous_directions_are_closed_under_scalar_blend
#print axioms EMClassification.MPCenters.mp_actual_native_blended_observer_has_same_continuity_and_true_rows
