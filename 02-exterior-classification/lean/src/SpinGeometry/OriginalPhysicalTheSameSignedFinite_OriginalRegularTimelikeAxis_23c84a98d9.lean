import C30RSeatSpin.OriginalPhysicalTheSameZeroTimeAngularStationaryColumnPreservesThePositiveThreeDimensionalCylinderUnderTheHorizontalTransformR2
import _native_ldh_flux_15.C30RSeatFluxCompatFaceGram

/-! The clock-free rank geometry must not assume that the original
Killing vector is time-oriented at the zero face. Transport the
actual original regular timelike axis by the inverse rank map; then
orthogonally project it away from the original signed graph's three
positive tangent columns and normalize it in this same metric. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 8500000

theorem the_actual_original_regular_timelike_column_is_still_timelike_in_the_true_clock_free_rank_metric_after_its_exact_inverse_rank_change
    (B : ChartBilinear) (T K : SpaceTimeModel) (d : ℝ)
    (sym : B K T=B T K) (q : 1+B T T≠0) :
    let K₀ := K+(B T K) • T
    nativeOriginalEndCylinderRankForm B T d K₀ K₀=d*B K K := by
  intro K₀
  have arm : B T K₀=(1+B T T)*B T K := by
    change B T (K+(B T K) • T)=_
    simp only [map_add,map_smul,smul_eq_mul]
    ring
  have square : B K₀ K₀=B K K+(2+B T T)*(B T K)^2 := by
    change B (K+(B T K) • T) (K+(B T K) • T)=_
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,sym]
    ring
  rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,arm,square]
  field_simp [q] <;> ring

theorem the_actual_signed_finite_graph_generates_its_smooth_clock_free_unit_normal_from_only_its_original_regular_axis_and_genuine_positive_three_column_Gram
    (O : Set SpaceModel) (B : SpaceModel→ChartBilinear) (T K : SpaceModel→SpaceTimeModel)
    (J : SpaceModel→SpaceModel→L[ℝ]SpaceTimeModel) (d : SpaceModel→ℝ)
    (bs : ContDiffOn ℝ ∞ B O) (ts : ContDiffOn ℝ ∞ T O) (ks : ContDiffOn ℝ ∞ K O)
    (js : ContDiffOn ℝ ∞ J O) (ds : ContDiffOn ℝ ∞ d O) :
    let q := fun y=>1+B y (T y) (T y)
    let G₀ := fun y=>nativeOriginalEndCylinderRankForm (B y) (T y) (d y)
    let K₀ := fun y=>K y+(B y (T y) (K y)) • T y
    let V := fun y i=>J y (endUnitAxis i)
    let n := fun y=>actualNativeFiniteFaceFutureNormal (G₀ y) (V y) (K₀ y)
    (∀y∈O,q y≠0 ∧ 0<d y ∧ B y (K y) (K y)<0 ∧ ∀u v,B y u v=B y v u) →
    (∀y∈O,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram (G₀ y) (V y)) v) →
    ContDiffOn ℝ ∞ n O ∧
    ∀y∈O,G₀ y (n y) (n y)= -1 ∧ G₀ y (n y) (K₀ y)<0 ∧ ∀v : SpaceModel,G₀ y (n y) (J y v)=0 := by
  intro q G₀ K₀ V n good pos
  have sTT : ContDiffOn ℝ ∞ (fun y=>B y (T y) (T y)) O := (bs.clm_apply ts).clm_apply ts
  have sq : ContDiffOn ℝ ∞ q O := contDiffOn_const.add sTT
  have csm : ContDiffOn ℝ ∞ (fun y=>(2+B y (T y) (T y))/(q y)^2) O :=
    (contDiffOn_const.add sTT).div (sq.pow 2) (fun y hy=>pow_ne_zero 2 (good y hy).1)
  have Ksm : ContDiffOn ℝ ∞ K₀ O := ks.add (((bs.clm_apply ts).clm_apply ks).smul ts)
  have Vsm (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>V y i) O := js.clm_apply contDiffOn_const
  have Gsm (a b : SpaceModel→SpaceTimeModel) (ac : ContDiffOn ℝ ∞ a O) (bc : ContDiffOn ℝ ∞ b O) :
      ContDiffOn ℝ ∞ (fun y=>G₀ y (a y) (b y)) O := by
    have u := (bs.clm_apply ac).clm_apply bc
    have v := (bs.clm_apply ts).clm_apply ac
    have w := (bs.clm_apply ts).clm_apply bc
    exact (ds.mul (u.sub ((csm.mul v).mul w))).congr
      (fun y _=>the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression
        (B y) (T y) (d y) (a y) (b y))
  have sym₀ (y : SpaceModel) (hy : y∈O) (u v : SpaceTimeModel) : G₀ y u v=G₀ y v u := by
    change nativeOriginalEndCylinderRankForm (B y) (T y) (d y) u v=
      nativeOriginalEndCylinderRankForm (B y) (T y) (d y) v u
    simp only [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression]
    rw [(good y hy).2.2.2 u v]
    ring
  have Kneg (y : SpaceModel) (hy : y∈O) : G₀ y (K₀ y) (K₀ y)<0 := by
    have eq := the_actual_original_regular_timelike_column_is_still_timelike_in_the_true_clock_free_rank_metric_after_its_exact_inverse_rank_change
      (B y) (T y) (K y) (d y) ((good y hy).2.2.2 _ _) (good y hy).1
    change G₀ y (K₀ y) (K₀ y)=d y*B y (K y) (K y) at eq
    rw [eq]
    exact mul_neg_of_pos_of_neg (good y hy).2.1 (good y hy).2.2.1
  let h := fun y=>actualNativeFiniteFaceGram (G₀ y) (V y)
  let a := fun y=>actualNativeFiniteFaceTangentialCoefficient (G₀ y) (V y) (K₀ y)
  let p := fun y=>actualNativeFiniteFaceOrthogonalTimelikePart (G₀ y) (V y) (K₀ y)
  have hsm (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i j) O := Gsm _ _ (Vsm i) (Vsm j)
  have hd (y : SpaceModel) (hy : y∈O) : (h y).det≠0 :=
    isUnit_iff_ne_zero.mp (actual_native_spin_h_det_unit (h y)
      (fun i j=>sym₀ y hy (V y i) (V y j)) (pos y hy))
  have ism (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>(h y)⁻¹ i j) O :=
    actualMatrix_inverse_coefficient_contDiffOn O h hsm hd i j
  have asm (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>a y i) O := by
    change ContDiffOn ℝ ∞ (fun y=>∑ j:Ix3,(h y)⁻¹ i j*G₀ y (K₀ y) (V y j)) O
    exact ContDiffOn.sum (fun j _=>(ism i j).mul (Gsm _ _ Ksm (Vsm j)))
  have psm : ContDiffOn ℝ ∞ p O := Ksm.sub (ContDiffOn.sum (fun i _=>(asm i).smul (Vsm i)))
  have Pneg (y : SpaceModel) (hy : y∈O) : G₀ y (p y) (p y)<0 :=
    (actual_native_finite_face_normal_from_its_true_rank_Gram_is_unit_future_and_has_zero_stationary_lapse_when_the_actual_T_is_tangent
      (G₀ y) (V y) (K₀ y) (sym₀ y hy) (pos y hy) (Kneg y hy)).1.trans_lt (Kneg y hy)
  have sqrtS : ContDiffOn ℝ ∞ (fun y=>Real.sqrt (-(G₀ y (p y) (p y)))) O :=
    (Gsm _ _ psm psm).neg.sqrt (fun y hy=>(neg_pos.mpr (Pneg y hy)).ne')
  have invS : ContDiffOn ℝ ∞ (fun y=>(Real.sqrt (-(G₀ y (p y) (p y))))⁻¹) O :=
    sqrtS.inv (fun y hy=>(Real.sqrt_pos.mpr (neg_pos.mpr (Pneg y hy))).ne')
  refine ⟨invS.smul psm,?_⟩
  intro y hy
  have pay := actual_native_finite_face_normal_from_its_true_rank_Gram_is_unit_future_and_has_zero_stationary_lapse_when_the_actual_T_is_tangent
      (G₀ y) (V y) (K₀ y) (sym₀ y hy) (pos y hy) (Kneg y hy)
  refine ⟨pay.2.1,pay.2.2.1,?_⟩
  intro v
  let f := (G₀ y (n y)).comp (J y)
  have ff (i : Ix3) : f (endUnitAxis i)=0 := pay.2.2.2.1 i
  change f v=0
  rw [←sum_smul_endUnitAxis v,map_sum]
  simp only [map_smul,ff,smul_zero,Finset.sum_const_zero]

#print axioms the_actual_original_regular_timelike_column_is_still_timelike_in_the_true_clock_free_rank_metric_after_its_exact_inverse_rank_change
#print axioms the_actual_signed_finite_graph_generates_its_smooth_clock_free_unit_normal_from_only_its_original_regular_axis_and_genuine_positive_three_column_Gram
end
end EMClassification.Tod3.C30RSeatFlux
