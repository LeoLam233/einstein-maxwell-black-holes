import integration_tod3.SpinActualNativeAsymptoticFrame
import Mathlib.Order.Filter.Finite

/-! The original asymptotic frame's inverse, connection, and first
derivative are uniformly controlled by the actual small metric jet.
This is the quantitative spatial part of C30R's growing spinor. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_spin_dual_frame_smooth_at_identity_slots (a b : Ix3) :
    ContDiffAt ℝ ∞ (fun g : SpinMetricSlots=>actualSpinFrame (actualSpinMetricOfSlots g) a b)
      actualSpinIdentitySlots := by
  let x := actualSpinIdentitySlots
  let g := actualSpinMetricOfSlots
  let p := fun v=>cholP (g v)
  let q := fun v=>cholQ (g v)
  let r := fun v=>cholR (g v)
  let s := fun v=>cholS (g v)
  let u := fun v=>cholU (g v)
  let w := fun v=>cholW (g v)
  have hp : ContDiffAt ℝ ∞ p x := actual_spin_coframe_smooth_at_identity_slots 0 0
  have hq : ContDiffAt ℝ ∞ q x := actual_spin_coframe_smooth_at_identity_slots 0 1
  have hr : ContDiffAt ℝ ∞ r x := actual_spin_coframe_smooth_at_identity_slots 0 2
  have hs : ContDiffAt ℝ ∞ s x := actual_spin_coframe_smooth_at_identity_slots 1 1
  have hu : ContDiffAt ℝ ∞ u x := actual_spin_coframe_smooth_at_identity_slots 1 2
  have hw : ContDiffAt ℝ ∞ w x := actual_spin_coframe_smooth_at_identity_slots 2 2
  have xi : g x=1 := rfl
  have p0 : p x≠0 := by simp [p,xi,cholP]
  have s0 : s x≠0 := by simp [s,xi,cholS,cholS2,cholQ,cholP]
  have w0 : w x≠0 := by simp [w,xi,cholW,cholW2,cholR,cholU,cholS,cholS2,cholQ,cholP]
  have ps0 : p x*s x≠0 := mul_ne_zero p0 s0
  have sw0 : s x*w x≠0 := mul_ne_zero s0 w0
  have psw0 : p x*s x*w x≠0 := mul_ne_zero ps0 w0
  fin_cases a <;> fin_cases b <;>
    first | exact hp.inv p0 | exact hq.neg.div (hp.mul hs) ps0 |
      exact ((hq.mul hu).sub (hr.mul hs)).div ((hp.mul hs).mul hw) psw0 |
      exact hs.inv s0 | exact hu.neg.div (hs.mul hw) sw0 |
      exact hw.inv w0 | exact contDiffAt_const

private theorem eventual_abs_two_of_tendsto_small
    {I : Type*} {l : Filter I} {q : I→ℝ} {m : ℝ}
    (H : Tendsto q l (𝓝 m)) (m₀ : |m|≤1) : ∀ᶠ i in l,|q i|≤2 := by
  have N : Tendsto (fun i=>|q i|) l (𝓝 |m|) := H.abs
  have V : ∀ᶠ i in l,|q i|<2 := N.eventually (gt_mem_nhds (by linarith only [m₀] : |m|<2))
  exact V.mono (fun _ v=>v.le)

theorem actual_native_asymptotic_frame_values
    {I : Type*} {l : Filter I} (h : SpatialCov2) (p : I→SpaceModel)
    (near : Tendsto (fun k i j=>h (p k) i j) l (𝓝 actualSpinIdentitySlots)) :
    ∀ᶠ k in l,∀ a b,|actualSpinCoframe (h (p k)) a b|≤2 ∧
      |actualSpinFrame (h (p k)) a b|≤2 := by
  refine Filter.eventually_all.2 (fun a=>Filter.eventually_all.2 (fun b=>?_))
  have U : |(1:SpinRealMatrix) a b|≤1 := by
    by_cases j : a=b <;> simp [Matrix.one_apply,j]
  have g : actualSpinMetricOfSlots actualSpinIdentitySlots=1 := rfl
  have F := (actual_spin_dual_frame_smooth_at_identity_slots a b).continuousAt.tendsto.comp near
  have P := (actual_spin_coframe_smooth_at_identity_slots a b).continuousAt.tendsto.comp near
  rw [g,actual_spin_cholesky_at_identity.2] at F
  rw [g,actual_spin_cholesky_at_identity.1] at P
  exact (eventual_abs_two_of_tendsto_small P U).and (eventual_abs_two_of_tendsto_small F U)

theorem actual_spin_matrix_product_slot_bound (P Q : SpinRealMatrix) (M N : ℝ) (Mp : 0≤M)
    (Hp : ∀ i j,|P i j|≤M) (Hq : ∀ i j,|Q i j|≤N) (a b : Ix3) :
    |(P*Q) a b|≤3*M*N := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have B (i : Ix3) : |P a i*Q i b|≤M*N := by
    rw [abs_mul]
    exact mul_le_mul (Hp a i) (Hq i b) (abs_nonneg _) Mp
  refine (Finset.sum_le_sum (fun i _=>B i)).trans ?_
  norm_num [Finset.sum_const, nsmul_eq_mul]
  apply le_of_eq
  ring

theorem actual_spin_Gamma_from_metric_axis_price
    (h : SpatialCov2) (x : SpaceModel) (M D : ℝ) (Mp : 0≤M)
    (inv : ∀ a b,|((h x)⁻¹) a b|≤M)
    (jet : ∀ i a b,|normCutSpatialPartial (fun y=>h y a b) x i|≤D)
    (i k j : Ix3) : |actualNativeSpinGamma h i x k j|≤(9/2)*M*D := by
  rw [actualNativeSpinGamma,norm_original_true_spatial_Christoffel_axes]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let d := fun a b c=>normCutSpatialPartial (fun y=>h y a b) x c
  have T (m : Ix3) : |d j m i+d i m j-d i j m|≤3*D := by
    have U := abs_add_le (d j m i) (d i m j)
    have V := abs_add_le (d j m i+d i m j) (-d i j m)
    rw [←sub_eq_add_neg,abs_neg] at V
    linarith only [U,V,jet i j m,jet j i m,jet m i j]
  have S (m : Ix3) :
      |((h x)⁻¹) k m*(d j m i+d i m j-d i j m)/2|≤M*(3*D)/2 := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul (inv k m) (T m) (abs_nonneg _) Mp) (by norm_num)
  refine (Finset.sum_le_sum (fun m _=>S m)).trans ?_
  norm_num [Finset.sum_const,nsmul_eq_mul]
  apply le_of_eq
  ring

def actualNativeMetricAxisJetCost (h : SpatialCov2) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,‖fderiv ℝ (fun y a b=>h y a b) x (endUnitAxis i)‖

theorem actual_native_metric_axis_slot_bounded (h : SpatialCov2) (x : SpaceModel) (i a b : Ix3)
    (hd : DifferentiableAt ℝ (fun y j k=>h y j k) x) :
    |normCutSpatialPartial (fun y=>h y a b) x i|≤actualNativeMetricAxisJetCost h x := by
  let A := fun (y : SpaceModel) (j k : Ix3)=>h y j k
  let P := actualSpinMetricSlotCLM a b
  let w : SpinMetricSlots := fderiv ℝ A x (endUnitAxis i)
  have E : normCutSpatialPartial (fun y=>h y a b) x i=w a b := by
    have D := P.hasFDerivAt.comp x hd.hasFDerivAt
    change HasFDerivAt (fun y=>h y a b) ((P:SpinMetricSlots→L[ℝ]ℝ).comp (fderiv ℝ A x)) x at D
    rw [normCutSpatialPartial,D.fderiv]
    rfl
  rw [E,←Real.norm_eq_abs]
  have H₁ : ‖w a b‖≤‖w a‖ := norm_le_pi_norm (f:=(w a : Tangent)) b
  have H₂ : ‖w a‖≤‖w‖ := norm_le_pi_norm (f:=(w : SpinMetricSlots)) a
  refine (H₁.trans H₂).trans ?_
  exact Finset.single_le_sum (f:=fun j : Ix3=>‖fderiv ℝ A x (endUnitAxis j)‖)
    (fun j _=>norm_nonneg _) (Finset.mem_univ i)

#print axioms actual_native_asymptotic_frame_values
#print axioms actual_spin_Gamma_from_metric_axis_price
#print axioms actual_native_metric_axis_slot_bounded
end
end EMClassification.Tod3.SpinClifford
