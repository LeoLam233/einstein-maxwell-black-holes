import TOD2_NORM_HEIGHT_ACTUAL_JACOBIAN_BOUND_R2
import TOD2_NORM_HEIGHT_TRANSVERSE_TRUE_WEIGHTS_R2

/-! Use the implicit derivative of the selected path itself.
The vertical price is absorbed in time before evaluating the
same path at t=1. Its horizontal power stays R(x)^(-δ). -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4390
set_option maxHeartbeats 2750000
local notation "X" => NormPlane

theorem norm_selected_height_endpoint_derivative_native_price
    (F : HeightPhase→ℝ) (reg : ContDiff ℝ (1+1) F) (Y : X→HeightPath)
    (x u : X) (Z δ K : ℝ) (z : 0<Z) (d : 0<δ) (d₁ : δ<1) (k0 : 0≤K)
    (YR : DifferentiableAt ℝ Y x)
    (roots : ∀ᶠ y in 𝓝 x,heightResidual F reg.continuous (y,Y y)=0)
    (vertical : let c := ((contDiff_succ_iff_fderiv.mp reg).2.2).continuous
      timeIntegralBudget (heightVerticalSlope F c (x,Y x))≤1/2)
    (horizontal : ∀t:Time,‖fderiv ℝ F (t.val,(x,Y x t)) (0,(u,0))‖≤
      K*(normTransverseRadius Z (t.val • x))^(-δ:ℝ)) :
    |fderiv ℝ (fun y=>Y y (⟨(1:ℝ),by norm_num⟩:Time)) x u|≤
      (2*K/(1-δ))*(normTransverseRadius Z x)^(-δ:ℝ) := by
  let c := ((contDiff_succ_iff_fderiv.mp reg).2.2).continuous
  let A := heightHorizontalSlope F c (x,Y x) u
  let t₁ : Time := ⟨1,by norm_num⟩
  let E := (ContinuousMap.evalCLM ℝ t₁ : HeightPath→L[ℝ]ℝ)
  have v := actual_height_graph_derivative_pays_vertical_L1 F reg Y x u YR roots vertical
  have de : fderiv ℝ (fun y=>Y y t₁) x=E.comp (fderiv ℝ Y x) :=
    (E.hasFDerivAt.comp x YR.hasFDerivAt).fderiv
  let W := fun t:ℝ=>(normTransverseRadius Z (t • x))^(-δ:ℝ)
  have R : Continuous (fun t:ℝ=>normTransverseRadius Z (t • x)) := by
    unfold normTransverseRadius
    fun_prop
  have WC : Continuous W := continuous_iff_continuousAt.mpr
    (fun t=>R.continuousAt.rpow_const (Or.inl (norm_transverse_radius_positive Z z (t • x)).ne'))
  have ac : Continuous (fun t:ℝ=>‖A (ParallelIVP.clamp t)‖) :=
    (A.continuous.comp ParallelIVP.clamp_continuous).norm
  have P : timeIntegralBudget A ≤ K*(∫s in (0:ℝ)..1,W s) := by
    unfold timeIntegralBudget
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (ac.intervalIntegrable _ _) ((continuous_const.mul WC).intervalIntegrable _ _)
    intro t ht
    have clamp : ParallelIVP.clamp t=⟨t,⟨ht.1.le,ht.2.le⟩⟩ :=
      ParallelIVP.clamp_eq ⟨t,ht.1.le,ht.2.le⟩
    rw [clamp]
    change ‖fderiv ℝ F (heightLift (x,Y x) ⟨t,ht.1.le,ht.2.le⟩) (0,(u,0))‖≤_
    rw [heightLift_apply]
    exact horizontal _
  have J := norm_height_true_horizontal_radial_price Z δ z d d₁ x
  change |fderiv ℝ (fun y=>Y y t₁) x u|≤_
  rw [de]
  calc
    _≤‖fderiv ℝ Y x u‖ := ContinuousMap.norm_coe_le_norm _ _
    _≤2*timeIntegralBudget A := v
    _≤2*(K*(∫s in (0:ℝ)..1,W s)) := mul_le_mul_of_nonneg_left P (by norm_num)
    _≤2*(K*((normTransverseRadius Z x)^(-δ:ℝ)/(1-δ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J k0) (by norm_num)
    _=_ := by ring

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_selected_height_endpoint_derivative_native_price
