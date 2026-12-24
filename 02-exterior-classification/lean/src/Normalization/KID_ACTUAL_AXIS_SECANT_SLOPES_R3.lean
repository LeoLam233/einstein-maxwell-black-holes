import TOD2_NORM_ACTUAL_KID_FINITE_NORM_READ
import TOD2_NORM_TRUE_COMMON_RADIAL_LIMIT_R5

/-! Exact late secants on the original positive and negative
ordinary rays. The leading L row is read before any estimate,
and all connection terms vanish like r^(-α). -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4210
set_option maxHeartbeats 1800000
local notation "E" => SpaceModel

theorem norm_KID_actual_signed_axis_secant
    (T : E→Ix4→ℝ) (L : E→Ix4×Ix4→ℝ) (J : Ix4×Ix4→ℝ)
    (R α B C : ℝ) (hR : 0<R) (ha : 0<α) (hB : 0≤B) (hC : 0≤C)
    (i : Ix3) (s : ℝ) (sign : |s|=1)
    (axisUnit : ‖endUnitAxis i‖=1)
    (Llim : Tendsto (fun r:ℝ=>L (r • (s • endUnitAxis i))) atTop (𝓝 J))
    (all : ∀x:E,R≤‖x‖→ContDiffAt ℝ 1 T x ∧ ‖T x‖/‖x‖≤B ∧
      ∀a:Ix4,|fderiv ℝ T x (endUnitAxis i) a-L x (i.succ,a)|≤
        C*‖x‖^(-1-α:ℝ)*‖T x‖) :
    Tendsto (fun r:ℝ=>r⁻¹ • T (r • (s • endUnitAxis i))) atTop
      (𝓝 (s • fun a:Ix4=>J (i.succ,a))) := by
  let u := s • endUnitAxis i
  let row : (Ix4×Ix4→ℝ)→(Ix4→ℝ) := fun z a=>z (i.succ,a)
  let D := fun r:ℝ=>fderiv ℝ T (r • u) u
  have unit : ‖u‖=1 := by dsimp [u];rw [norm_smul,Real.norm_eq_abs,sign,axisUnit,mul_one]
  have N (r : ℝ) (hr : R≤r) : ‖r • u‖=r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hR.trans_le hr),unit,mul_one]
  have q (r : ℝ) (hr : R≤r) : R≤‖r • u‖ := by rw [N r hr];exact hr
  have c : Continuous row := continuous_pi (fun a=>continuous_apply (i.succ,a))
  have zz : Tendsto (fun r:ℝ=>s • row (L (r • u))) atTop (𝓝 (s • row J)) :=
    tendsto_const_nhds.smul (c.continuousAt.tendsto.comp Llim)
  have err (r : ℝ) (hr : r≥R) : ‖D r-s • row (L (r • u))‖≤(C*B)*r^(-α:ℝ) := by
    have rp := hR.trans_le hr
    have w0 := Real.rpow_nonneg rp.le (-1-α:ℝ)
    have pow : r^(-1-α:ℝ)*r=r^(-α:ℝ) := by
      calc
        _ = r^(-1-α:ℝ)*r^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add rp];congr 1;ring
    have Bprice : ‖T (r • u)‖≤B*r := by
      have z := (all (r • u) (q r hr)).2.1
      rw [N r hr] at z
      exact (div_le_iff₀ rp).mp z
    have small (a:Ix4) := (all (r • u) (q r hr)).2.2 a
    let V := fderiv ℝ T (r • u) (endUnitAxis i)
    have eq : D r-s • row (L (r • u))=s • (V-row (L (r • u))) := by
      change (fderiv ℝ T (r • u)) (s • endUnitAxis i)-s • row (L (r • u))=_
      rw [map_smul,smul_sub]
    rw [eq,norm_smul,Real.norm_eq_abs,sign,one_mul]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    change |V a-L (r • u) (i.succ,a)|≤_
    calc
      _ ≤ C*‖r • u‖^(-1-α:ℝ)*‖T (r • u)‖ := small a
      _ ≤ C*r^(-1-α:ℝ)*(B*r) := by rw [N r hr];exact mul_le_mul_of_nonneg_left Bprice (mul_nonneg hC w0)
      _ = _ := by calc
        _ = C*B*(r^(-1-α:ℝ)*r) := by ring
        _ = _ := by rw [pow]
  have er : Tendsto (fun r:ℝ=>D r-s • row (L (r • u))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have small : Tendsto (fun r:ℝ=>(C*B)*r^(-α:ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop ha).const_mul (C*B)
    exact squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ((eventually_ge_atTop R).mono err) small
  have dl : Tendsto D atTop (𝓝 (s • row J)) := by
    simpa only [sub_add_cancel,zero_add] using er.add zz
  have cD : ContinuousOn D (Ici R) := by
    intro r hr
    let P : ℝ→E := fun t=>t • u
    have cn : Continuous P := continuous_id.smul continuous_const
    have hp : ContinuousAt (fderiv ℝ T) (P r) :=
      ((all (r • u) (q r hr)).1.fderiv_right (m:=0) (by simp)).continuousAt
    exact ((ContinuousLinearMap.apply ℝ (Ix4→ℝ) u).continuous.continuousAt.comp
      (hp.comp cn.continuousAt)).continuousWithinAt
  have ev (r : ℝ) (hr : R≤r) : HasDerivAt (fun t:ℝ=>T (t • u)) (D r) r := by
    have hq := (hasDerivAt_id' r).smul_const u
    rw [one_smul] at hq
    exact ((all (r • u) (q r hr)).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r hq
  exact norm_radial_secants_follow_derivative (fun r:ℝ=>T (r • u)) D (s • row J) R ev cD dl

end
end EMClassification
#print axioms EMClassification.norm_KID_actual_signed_axis_secant

