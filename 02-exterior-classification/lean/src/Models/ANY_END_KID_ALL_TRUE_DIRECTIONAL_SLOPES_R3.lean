
import TOD2_ANY_END_KID_20_R3
import TOD2_NORM_KID_ACTUAL_AXIS_SECANT_SLOPES_R3

/-! C30R L374–376 on any actual initial end. The leading skew acts on
the whole spatial direction, not just the chosen three Cartesian rays;
the same true T and differentiated ∇T occur in the limits. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel

def anyEndKIDDirectionalSkew (u:E) : (Ix4×Ix4→ℝ)→L[ℝ](Ix4→ℝ) :=
  ∑ i:Ix3,u i • (ContinuousLinearMap.pi fun a:Ix4=>
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4×Ix4=>ℝ) (i.succ,a))

theorem anyEnd_KID_directional_skew_reads_all_axis_rows (u:E) (L:Ix4×Ix4→ℝ) (a:Ix4) :
    anyEndKIDDirectionalSkew u L a=∑ i:Ix3,u i*L (i.succ,a) := by
  simp [anyEndKIDDirectionalSkew,smul_eq_mul]

theorem anyEnd_KID_all_directional_errors_from_same_true_axis_price
    (T:E→Ix4→ℝ) (x u:E) (L:Ix4×Ix4→ℝ) (C:ℝ) (C0:0≤C)
    (h:∀i:Ix3,∀a:Ix4,|fderiv ℝ T x (endUnitAxis i) a-L (i.succ,a)|≤C) :
    ‖fderiv ℝ T x u-anyEndKIDDirectionalSkew u L‖≤3*C*‖u‖ := by
  have Eqs : fderiv ℝ T x u=∑ i:Ix3,u i • fderiv ℝ T x (endUnitAxis i) := by
    conv_lhs => rw [←sum_smul_endUnitAxis u]
    simp only [map_sum,map_smul]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro a
  rw [Real.norm_eq_abs,Pi.sub_apply,anyEnd_KID_directional_skew_reads_all_axis_rows]
  have A := congrArg (fun v:Ix4→ℝ=>v a) Eqs
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at A
  rw [A,←Finset.sum_sub_distrib]
  calc
    _ = |∑ i:Ix3,u i*(fderiv ℝ T x (endUnitAxis i) a-L (i.succ,a))| := by
      simp only [mul_sub]
    _≤∑ i:Ix3,|u i*(fderiv ℝ T x (endUnitAxis i) a-L (i.succ,a))| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i:Ix3,‖u‖*C := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have U : |u i|≤‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
      exact mul_le_mul U (h i a) (abs_nonneg _) (norm_nonneg _)
    _=3*C*‖u‖ := by simp;ring

theorem anyEnd_KID_same_true_ray_derivative_and_secant
    (T:E→Ix4→ℝ) (L:E→Ix4×Ix4→ℝ) (J:Ix4×Ix4→ℝ)
    (u:E) (hu:‖u‖=1) (R α B C:ℝ) (R0:0<R) (α0:0<α) (_B0:0≤B) (C0:0≤C)
    (Llim:Tendsto (fun r:ℝ=>L (r • u)) atTop (𝓝 J))
    (K:∀x:E,R≤‖x‖→ContDiffAt ℝ 1 T x∧‖T x‖/‖x‖≤B∧
       ∀i:Ix3,∀a:Ix4,|fderiv ℝ T x (endUnitAxis i) a-L x (i.succ,a)|≤
         C*‖x‖^(-1-α:ℝ)*‖T x‖) :
    Tendsto (fun r:ℝ=>fderiv ℝ T (r • u) u) atTop (𝓝 (anyEndKIDDirectionalSkew u J)) ∧
    Tendsto (fun r:ℝ=>r⁻¹ • T (r • u)) atTop (𝓝 (anyEndKIDDirectionalSkew u J)) := by
  let D:=fun r:ℝ=>fderiv ℝ T (r • u) u
  let H:=anyEndKIDDirectionalSkew u
  have nn (r:ℝ) (hr:R≤r) : ‖r • u‖=r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (R0.trans_le hr),hu,mul_one]
  have RD (r:ℝ) (hr:R≤r) : R≤‖r • u‖ := (nn r hr).symm ▸ hr
  have Z : Tendsto (fun r:ℝ=>H (L (r • u))) atTop (𝓝 (H J)) :=
    H.continuous.continuousAt.tendsto.comp Llim
  have price (r:ℝ) (hr:R≤r) : ‖D r-H (L (r • u))‖≤(3*C*B)*r^(-α:ℝ) := by
    have h := K (r • u) (RD r hr)
    have r0:=R0.trans_le hr
    have A := (anyEnd_KID_all_directional_errors_from_same_true_axis_price T (r • u) u (L (r • u))
      (C*‖r • u‖^(-1-α:ℝ)*‖T (r • u)‖) (by positivity) h.2.2)
    rw [hu,mul_one,nn r hr] at A
    have cap := h.2.1
    rw [nn r hr] at cap
    have X := (div_le_iff₀ r0).mp cap
    have pow : r^(-1-α:ℝ)*r=r^(-α:ℝ) := by
      calc
        _ = r^(-1-α:ℝ)*r^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add r0];congr 1;ring
    have Y0 : 0≤3*(C*r^(-1-α:ℝ)) := mul_nonneg (by norm_num) (mul_nonneg C0 (Real.rpow_nonneg r0.le _))
    calc
      _≤3*(C*r^(-1-α:ℝ)*‖T (r • u)‖) := A
      _=3*(C*r^(-1-α:ℝ))*‖T (r • u)‖ := by ring
      _≤3*(C*r^(-1-α:ℝ))*(B*r) := mul_le_mul_of_nonneg_left X Y0
      _=(3*C*B)*(r^(-1-α:ℝ)*r) := by ring
      _=_ := by rw [pow]
  have err : Tendsto (fun r:ℝ=>D r-H (L (r • u))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have cap : Tendsto (fun r:ℝ=>(3*C*B)*r^(-α:ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop α0).const_mul (3*C*B)
    exact squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ((eventually_ge_atTop R).mono price) cap
  have dl : Tendsto D atTop (𝓝 (H J)) := by
    simpa only [sub_add_cancel,zero_add] using err.add Z
  have cD : ContinuousOn D (Ici R) := by
    intro r hr
    let X : ℝ→E := fun t=>t • u
    have cn : Continuous X := continuous_id.smul continuous_const
    have hp : ContinuousAt (fderiv ℝ T) (X r) :=
      ((K (r • u) (RD r hr)).1.fderiv_right (m:=0) (by simp)).continuousAt
    exact ((ContinuousLinearMap.apply ℝ (Ix4→ℝ) u).continuous.continuousAt.comp
      (hp.comp cn.continuousAt)).continuousWithinAt
  have ev (r:ℝ) (hr:R≤r) : HasDerivAt (fun t:ℝ=>T (t • u)) (D r) r := by
    have hq:=(hasDerivAt_id' r).smul_const u
    rw [one_smul] at hq
    exact ((K (r • u) (RD r hr)).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r hq
  exact ⟨dl,norm_radial_secants_follow_derivative (fun r:ℝ=>T (r • u)) D (H J) R ev cD dl⟩

end
end EMClassification
#print axioms EMClassification.anyEnd_KID_directional_skew_reads_all_axis_rows
#print axioms EMClassification.anyEnd_KID_all_directional_errors_from_same_true_axis_price
#print axioms EMClassification.anyEnd_KID_same_true_ray_derivative_and_secant
