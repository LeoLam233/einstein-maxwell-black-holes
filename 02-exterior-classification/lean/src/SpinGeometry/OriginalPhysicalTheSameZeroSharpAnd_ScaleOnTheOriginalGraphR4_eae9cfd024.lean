import C30RSeatHorizontalGlobalTensor
import C30RSeatSpin.OriginalPhysicalTheFinalSectionClockAndItsClockFreeRankMetricUseExactlyTheSameUnitNormalWithTheTrueErnstLapseFactorR2
import _native_ldh_flux_15.C30RSeatFluxActualGraphClock

/-! The auxiliary canonical sharp metric and the actual final Gauss
metric are different four-tensors. On this same final graph they
differ exactly by L^(2/3). Moreover its positive-side scale is
recovered rationally from the original timelike regular column, the
sharp metric on that column, and the original stationary norm. This
scale can therefore continue evenly in the genuine signed finite
writer without requiring an extra choice of even Ernst primitive. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6700

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem the_actual_final_section_tangents_keep_the_same_canonical_zero_sharp_metric_times_its_exact_scale_recovered_from_any_true_regular_timelike_column
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ}
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (unit : D.a=1) (ea : D.electric=Q.a) (eb : D.magnetic=Q.b) (et : D.twist=Q.ψ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (p : OrbitSpace H.flow H.outside) (K : SpaceTimeModel) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let x := κ p
    let B : ChartBilinear := H.g x
    let T : SpaceTimeModel := H.T x
    let q := 1+B T T
    let B₀ := fun u v=>B u v-((2+B T T)/q^2)*(B T u*B T v)
    let g₁ := c30rGlobalSharpTensor Q 0 x
    let ell := c30rGlobalL Q 0 x
    let C := (g₁ K K/(q*B₀ K K))^2
    let G := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ x
    ContMDiff CutModel STModel ∞ σ → c30rOriginalF H x<1 → B K K<0 →
    0<C ∧ C=ell^(2/3:ℝ) ∧ B₀ K K<0 ∧
    ∀v w : SpaceModel,
      let v₀ := mfderiv CutModel STModel κ p v
      let w₀ := mfderiv CutModel STModel κ p w
      G v₀ w₀=C*g₁ v₀ w₀ := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro κ x B T q B₀ g₁ ell C G ss hf tk
  let d := actualPhysicalD H Q.a Q.b Q.ψ 0 x
  let dt : SpaceTimeModel→L[ℝ]ℝ := mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  have qp : 0<q := by
    change 0<1+B T T
    change -(B T T)<1 at hf
    linarith only [hf]
  have dp : 0<d := by
    have a := c30rPhysicalDenominator_interval_floor Q 0 le_rfl zero_le_one x
      (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q x hf)
    exact (sq_pos_of_pos a.1).trans_le a.2.2.1
  have f₀ : c30rOriginalF H x= -(B T T) := rfl
  have lam : c30rSourceLambda (0:ℝ)=1 := by norm_num [c30rSourceLambda]
  have leq : ell=d/q := by
    change d/(sharpQ (c30rSourceLambda 0) (c30rOriginalF H x))=d/q
    rw [lam,f₀]
    simp [sharpQ,q,sub_neg_eq_add]
  have lp : 0<ell := leq.symm ▸ div_pos dp qp
  have mulD : ell*q=d := by rw [leq,div_mul_cancel₀ _ qp.ne']
  have coeff : c30rRankWeight H 0 x=(2+B T T)/q^2 := by
    change sharpC (c30rSourceLambda 0) (c30rOriginalF H x)/
      (sharpQ (c30rSourceLambda 0) (c30rOriginalF H x))^2=(2+B T T)/q^2
    rw [lam,f₀]
    simp [sharpC,sharpQ,q,sub_neg_eq_add]
  have sharp (u v : TVec x) : g₁ u v=(ell^(-(2/3):ℝ)*d)*B₀ u v := by
    have read := c30rGlobalSharpEval Q 0 x u v
    rw [coeff] at read
    exact read
  have col : B₀ K K<0 := by
    have cp : 0≤(2+B T T)/q^2 := by
      apply div_nonneg
      · change 0<1+B T T at qp
        linarith only [qp]
      · exact sq_nonneg _
    exact (sub_le_self _ (mul_nonneg cp (mul_self_nonneg _))).trans_lt tk
  have rat : g₁ K K/(q*B₀ K K)=ell^(1/3:ℝ) := by
    calc
      _=ell^(-(2/3):ℝ)*ell := by
        have read : g₁ K K=(ell^(-(2/3):ℝ)*d)*B₀ K K := sharp K K
        rw [read,←mulD]
        calc
          _=((ell^(-(2/3):ℝ)*ell)*(q*B₀ K K))/(q*B₀ K K) := by ring
          _=_ := mul_div_cancel_right₀ _ (mul_ne_zero qp.ne' col.ne)
      _=ell^(-(2/3):ℝ)*ell^(1:ℝ) := by rw [Real.rpow_one]
      _=_ := by rw [←Real.rpow_add lp]; norm_num
  have Cval : C=ell^(2/3:ℝ) := by
    change (g₁ K K/(q*B₀ K K))^2=_
    rw [rat,pow_two,←Real.rpow_add lp]
    norm_num
  have cancel : ell^(2/3:ℝ)*ell^(-(2/3):ℝ)=1 := by
    rw [←Real.rpow_add lp,add_neg_cancel,Real.rpow_zero]
  have ern : knActualRawPhysicalMarkedErnst H D x=actualPhysicalErnst H Q.a Q.b Q.ψ x := by
    apply Complex.ext <;>
      simp [knActualRawPhysicalMarkedErnst,actualPhysicalErnst,unit,ea,eb,et,pow_two,Complex.mul_re,Complex.mul_im]
  have dval : d=Complex.normSq ((1-knActualRawPhysicalMarkedErnst H D x)/2) := by
    rw [ern]
    change Complex.normSq (denominator ((1-actualPhysicalErnst H Q.a Q.b Q.ψ x)/2) ((0:ℝ):ℂ))=_
    simp [denominator]
  have angle : chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2)=
      (1-knActualRawPhysicalMarkedErnst H D x)/2 := by
    simp [chiAngle,cosAngle,denominator,Real.cos_pi_div_two]
  have sym (u v : SpaceTimeModel) : B u v=B v u := H.norm_original_g_is_symmetric_at_physical_tangents x u v
  obtain ⟨_,cT,tan⟩ :=
    from_the_original_ADM_clock_and_true_smooth_section_alone_its_tangent_time_rows_and_Killing_time_row_are_exact H D σ sec ss p
  have ctₐ : dt (D.a⁻¹ • T)=(1:ℝ) := by
    change (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x :
      TVec x→L[ℝ]ℝ) (D.a⁻¹ • T)=(1:ℝ)
    exact cT
  have ct : dt T=1 := by simpa only [unit,inv_one,one_smul] using ctₐ
  obtain ⟨pair,stay,_,_⟩ :=
    the_same_final_section_unit_normal_and_Killing_lapse_are_read_in_its_clock_free_rank_metric_by_the_exact_original_stationary_clock_factor
      B T dt d dp.ne' qp.ne' ct sym
  have phys (u v : SpaceTimeModel) : G u v=knActualOriginalSectionTransformedMetricCLM B T dt d u v := by
    change knActualOriginalSectionTransformedMetricCLM B (D.a⁻¹ • T) dt
      (Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2))) u v=_
    rw [unit,inv_one,one_smul,angle,←dval]
  refine ⟨Cval.symm ▸ Real.rpow_pos_of_pos lp (2/3:ℝ),Cval,col,?_⟩
  intro v w v₀ w₀
  let a : SpaceTimeModel := v₀
  let b : SpaceTimeModel := w₀
  have av : dt a=0 := tan v
  have aw : dt b=0 := tan w
  have rank : nativeOriginalEndCylinderRankForm B T d a b=d*B₀ a b := by
    calc
      _=d*(B a b-((2+B T T)/q^2)*B T a*B T b) :=
        the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression B T d a b
      _=_ := by
        dsimp only [B₀]
        rw [mul_assoc ((2+B T T)/q^2) (B T a) (B T b)]
  have same : knActualOriginalSectionTransformedMetricCLM B T dt d a b=
      nativeOriginalEndCylinderRankForm B T d a b := by
    exact (pair a b).trans (by rw [stay a av,stay b aw])
  have left : G v₀ w₀=d*B₀ v₀ w₀ :=
    (phys a b).trans (same.trans rank)
  have right : g₁ v₀ w₀=(ell^(-(2/3):ℝ)*d)*B₀ v₀ w₀ := sharp v₀ w₀
  calc
    _=d*B₀ v₀ w₀ := left
    _=ell^(2/3:ℝ)*((ell^(-(2/3):ℝ)*d)*B₀ v₀ w₀) := by
      rw [←mul_assoc,←mul_assoc,cancel,one_mul]
    _=C*g₁ v₀ w₀ := by rw [Cval,right]

#print axioms the_actual_final_section_tangents_keep_the_same_canonical_zero_sharp_metric_times_its_exact_scale_recovered_from_any_true_regular_timelike_column
end
end EMClassification.Tod3.C30RSeatFlux
