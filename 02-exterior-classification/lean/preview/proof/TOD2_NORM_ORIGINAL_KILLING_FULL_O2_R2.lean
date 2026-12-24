import TOD2_NORM_ORIGINAL_KID_COMMON_ACTUAL_LIMIT_R13
import TOD2_NORM_ORIGINAL_ACTUAL_KID_SECOND_END_RATES_R7

/-! Close all ordinary O₂ weights for the original common
Killing lower limit, on the same physical cut and with the
same nonzero p. The ∂L term is paid by the true curvature. -/
namespace EMClassification
open Filter Set
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2250000
local notation "E" => SpaceModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_Killing_full_same_limit_O2
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∃C>0,∃p:Ix4→ℝ,p≠0 ∧
      (∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>H.normOriginalGlobalKillingRows (r • u)) atTop (𝓝 p)) ∧
      ∀x:E,R<‖x‖→
        (∀a:Ix4,|H.normOriginalGlobalKillingRows x a|≤C ∧
          |H.normOriginalGlobalKillingRows x a-p a|≤C*‖x‖^(-H.selectedEnd.exponent:ℝ)) ∧
        (∀a:Ix4,∀i:Ix3,|fderiv ℝ (fun y=>H.normOriginalGlobalKillingRows y a) x
          (endUnitAxis i)|≤C*‖x‖^(-1-H.selectedEnd.exponent:ℝ)) ∧
        (∀a:Ix4,∀i j:Ix3,|fderiv ℝ (fun y=>fderiv ℝ (fun z=>H.normOriginalGlobalKillingRows z a)
          y (endUnitAxis i)) x (endUnitAxis j)|≤C*‖x‖^(-2-H.selectedEnd.exponent:ℝ)) := by
  obtain ⟨R₁,r₁,A,a0,p,hp,lim,_limL,P⟩ := H.norm_original_actual_Killing_common_nonzero_limit
  obtain ⟨R₂,r₂,B,b0,Q⟩ := H.norm_original_full_KID_rates
  let R := max R₁ R₂
  let α := H.selectedEnd.exponent
  let K := A+2*B*A
  have K0 : 0≤K := by positivity
  have AK : A≤K := by dsimp only [K]; linarith only [show 0≤2*B*A by positivity]
  have BK : 2*B*A≤K := by dsimp only [K]; linarith only [a0]
  have actual (x : E) (hx:R<‖x‖) :
      let w := ‖x‖^(-1-α:ℝ)
      let v := ‖x‖^(-2-α:ℝ)
      (∀a:Ix4,|H.normOriginalGlobalKillingRows x a|≤K) ∧
      (∀a:Ix4,∀j:Ix3,|fderiv ℝ (fun y=>H.normOriginalGlobalKillingRows y a) x (endUnitAxis j)|≤K*w) ∧
      (∀a b:Ix4,∀j:Ix3,|fderiv ℝ (fun y=>H.normOriginalGlobalKillingSkew y a b) x (endUnitAxis j)|≤K*v) := by
    intro w v
    have x₁ : R₁≤‖x‖ := (le_max_left R₁ R₂).trans hx.le
    have x₂ : R₂<‖x‖ := (le_max_right R₁ R₂).trans_lt hx
    have rp : 1≤‖x‖ := ((le_max_right H.R 1).trans r₂).trans x₂.le
    have xW := norm_original_AF_power_products ‖x‖ α rp H.selectedEnd.af.1
    have U (a : Ix4) : |H.normOriginalGlobalKillingRows x a|≤A := by
      have V := (pi_norm_le_iff_of_nonneg a0.le).mp (P x x₁).1 a
      simpa only [ClassificationInput.normOriginalKIDValueVec,Real.norm_eq_abs] using V
    have T : ‖H.normOriginalKIDSkewVec x‖≤A*w :=
      le_trans (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ H.normOriginalKIDValueVec x))) (P x x₁).2.2
    have L (a b : Ix4) : |H.normOriginalGlobalKillingSkew x a b|≤A*w := by
      have V := (pi_norm_le_iff_of_nonneg (mul_nonneg a0.le xW.1)).mp T (a,b)
      simpa only [ClassificationInput.normOriginalKIDSkewVec,Real.norm_eq_abs] using V
    refine ⟨fun a=>(U a).trans AK,fun a j=>?_,fun a b j=>?_⟩
    · have D := ((Q x x₂ j a a).2 A (A*w) a0.le (mul_nonneg a0.le xW.1) U L).2.1
      exact (D.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right BK xW.1)
    · have D := ((Q x x₂ j a b).2 A (A*w) a0.le (mul_nonneg a0.le xW.1) U L).2.2
      have Z := mul_le_mul_of_nonneg_left xW.2.2 (by positivity : 0≤B*A)
      have W : B*v*A+B*w*(A*w)≤(2*B*A)*v := by nlinarith only [Z]
      exact (D.trans W).trans (mul_le_mul_of_nonneg_right BK xW.2.1)
  obtain ⟨R',r',J,j0,Second⟩ := H.norm_original_actual_KID_second_end_bound R K K0 actual
  let C := 1+K+J
  have c0 : 0<C := by positivity
  have CK : K≤C := by dsimp [C];linarith only [j0]
  have CJ : J≤C := by dsimp [C];linarith only [K0]
  refine ⟨R',(le_max_left _ _).trans r',C,c0,p,hp,lim,fun x hx=>?_⟩
  have xR : R<‖x‖ := ((le_max_right (max H.R 1) R).trans r').trans_lt hx
  have x₁ : R₁≤‖x‖ := (le_max_left R₁ R₂).trans xR.le
  have xP := P x x₁
  have pos : 0≤C*‖x‖^(-α:ℝ) := mul_nonneg c0.le (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨fun a=>⟨((actual x xR).1 a).trans CK,?_⟩,
    fun a i=>((actual x xR).2.1 a i).trans
      (mul_le_mul_of_nonneg_right CK (Real.rpow_nonneg (norm_nonneg _) _)),
    fun a i j=>(Second x hx i j a).trans
      (mul_le_mul_of_nonneg_right CJ (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have U := xP.2.1.trans (mul_le_mul_of_nonneg_right (AK.trans CK) (Real.rpow_nonneg (norm_nonneg _) _))
  have Z := (pi_norm_le_iff_of_nonneg pos).mp U a
  simpa only [Pi.sub_apply,Real.norm_eq_abs,ClassificationInput.normOriginalKIDValueVec] using Z

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_Killing_full_same_limit_O2

