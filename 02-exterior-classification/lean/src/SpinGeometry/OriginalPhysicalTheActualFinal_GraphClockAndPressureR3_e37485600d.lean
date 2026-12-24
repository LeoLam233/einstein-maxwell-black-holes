import C30RSeatSpin.OriginalPhysicalTheFinalSectionClockAndItsClockFreeRankMetricUseExactlyTheSameUnitNormalWithTheTrueErnstLapseFactorR2
import C30RSeatSpin.OriginalPhysicalTheTrueOriginalShearedGraphCoordinatesReadTheSameKillingLapseWithoutChoosingItsNormalAgainR2

/-! The final-section Killing lapse is the one already in the actual
Gauss book. The native corotating writer supplies its full differential,
then the exact original stationary clock identifies its lapse with the
same sheared graph pressure. No new physical unit normal is supplied. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic Recovery StationaryRicci StationaryTransform ChartCovariance KNConverse
open scoped Topology Matrix BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace W S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_actual_final_section_Killing_lapse_of_its_same_original_unit_normal_is_the_true_sheared_clock_leg_times_the_original_Ernst_factor
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen)
    (q : Q) (ν : TVec (σ q).val) (write : E→M) (z t : E) (p : Ix3→ℝ) :
    letI : ChartedSpace W Q := H.actualOrbitChartedSpace
    let x := (σ q).val
    let T : E := D.a⁻¹ • H.T x
    let G : ChartBilinear := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ x
    let J : E→L[ℝ]E := mfderiv NativeSpaceTimeModel STModel write z
    let R := restMassActualNativeSpacetimeTensorPull write H.g
    let U := (1-knActualRawPhysicalMarkedErnst H D x)/2
    let d := Complex.normSq U
    let Mc := actualOriginalEndClockFreeWrittenAmbient R (fun _=>t) (fun _=>U) z
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    write z=x → J t=T → U≠0 → 1+H.g x T T≠0 → IsUnit Mc.det →
    G ν ν= -1 →
    (∀v : TangentSpace CutModel q,G ν (mfderiv CutModel STModel (fun a=>(σ a).val) q v)=0) →
    (∀i : Ix3,∃v : TangentSpace CutModel q,
      J (eAxis i.succ+p i • eAxis 0)=mfderiv CutModel STModel (fun a=>(σ a).val) q v) →
    -((actualFillingGraphShearedMetric Mc p)⁻¹ 0 0)*(-(G ν T))^2 =
      (((1+H.g x T T)/d)*(t 0-∑i : Ix3,p i*t i.succ))^2 := by
  letI : ChartedSpace W Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro x T G J R U d Mc sec ss place tRead un qn nonsing unit orth actualLeg
  change E at ν
  let B : ChartBilinear := H.g x
  let dt : E→L[ℝ]ℝ := mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let K := fun a : Q=>(σ a).val
  let c := actualRecoveryOriginalSectionClock H D σ
  let fac := (1+B T T)/d
  let P : E→L[ℝ]E := ContinuousLinearMap.id ℝ E+(((fac-1) • dt).smulRight T)
  let B0 := nativeOriginalEndCylinderRankForm B T d
  have q0 : 1+B T T≠0 := qn
  have d0 : d≠0 := (Complex.normSq_pos.mpr un).ne'
  have t1 : dt T=1 :=
    kn_actual_every_original_DOC_point_reads_the_section_clocks_native_differential_on_the_ADM_time_normalized_genuine_Killing_field_as_exactly_one_before_choosing_any_spatial_atlas
      H D σ (σ q) ss
  have sy (a b : E) : B a b=B b a := actualMetric_symmetry H.g H.lorentz x a b
  have ts : G=knActualOriginalSectionTransformedMetricCLM B T dt d := by
    change knActualOriginalSectionTransformedMetricCLM B T dt (Complex.normSq (chiAngle U (Real.pi/2)))=_
    rw [kn_sZero_actual_angle_uses_U]
  have clk0 (a : Q) : c (K a)=0 := by
    change actualRecoveryExtendDOC H 0 _ (σ a).val=_
    rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ (σ a),sec,sub_self,mul_zero]
  have soft : ContMDiff CutModel STModel ∞ K :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  have ck : MDifferentiableAt STModel RModel c x :=
    (kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H D σ ss (σ q)).mdifferentiableAt (by simp)
  have dK (v : TangentSpace CutModel q) : dt (mfderiv CutModel STModel K q v)=0 := by
    have zero : c ∘ K=(fun _ : Q=>(0:ℝ)) := funext clk0
    have md : mfderiv CutModel RModel (c ∘ K) q=0 := by rw [zero]; simp
    rw [mfderiv_comp q ck ((soft q).mdifferentiableAt (by simp))] at md
    exact congrArg (fun L : TangentSpace CutModel q→L[ℝ]ℝ=>L v) md
  have pair :=
    the_same_final_section_unit_normal_and_Killing_lapse_are_read_in_its_clock_free_rank_metric_by_the_exact_original_stationary_clock_factor
      B T dt d d0 q0 t1 sy
  have cmp (u v : E) : G u v=B0 (P u) (P v) := by rw [ts]; exact pair.1 u v
  have pOn (i : Ix3) : P (J (eAxis i.succ+p i • eAxis 0))=J (eAxis i.succ+p i • eAxis 0) := by
    obtain ⟨v,h⟩:=actualLeg i
    have hd : dt (J (eAxis i.succ+p i • eAxis 0))=0 := by rw [h]; exact dK v
    exact pair.2.1 _ hd
  have pT : P T=fac • T := pair.2.2.1
  have clockFree (a b : E) :
      nativeOriginalEndCylinderRankForm (chartB R z) t d a b=B0 (J a) (J b) := by
    have raw (v w : E) : chartB R z v w=B (J v) (J w) := by
      have h := the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns write H.g z v w
      change chartB R z v w=H.g (write z) (J v) (J w) at h
      rwa [place] at h
    change nativeOriginalEndCylinderRankForm (chartB R z) t d a b=
      nativeOriginalEndCylinderRankForm B T d (J a) (J b)
    rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,
      the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression]
    simp only [raw,tRead]
  have axes (i j : Ix4) : Mc i j=B0 (J (eAxis i)) (J (eAxis j)) :=
    clockFree _ _
  have frame (u v : E) : chartB (fun _=>Mc) 0 u v=B0 (J u) (J v) := by
    rw [chartB_eval]
    conv_rhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,axes]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have inj : Injective J := by
    intro u v uv
    let w:=u-v
    have hw : J w=0 := by rw [show J w=J u-J v from map_sub _ _ _,uv,sub_self]
    have mat : Mc *ᵥ w.ofLp=0 := by
      ext i
      have val := frame (eAxis i) w
      simp only [hw,map_zero] at val
      rw [chartB_eval] at val
      simpa [Matrix.mulVec,dotProduct,eAxis,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm] using val
    have lift := congrArg (fun a : Ix4→ℝ=>Mc⁻¹ *ᵥ a) mat
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ nonsing,Matrix.one_mulVec,Matrix.mulVec_zero] at lift
    apply sub_eq_zero.mp
    apply WithLp.ofLp_injective 2
    exact lift
  have sur : Surjective J := (LinearMap.injective_iff_surjective (f:=J.toLinearMap)).mp inj
  obtain ⟨n,nn⟩ := sur (P ν)
  have φ (u v : E) : frameTwoEval Mc u.ofLp v.ofLp=B0 (J u) (J v) := by
    rw [←frame u v,chartB_eval]
    simp only [frameTwoEval,dotProduct,Matrix.mulVec,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have phys : G ν T=fac*frameTwoEval Mc n.ofLp t.ofLp := by
    calc
      _=B0 (P ν) (P T) := cmp ν T
      _=fac*B0 (P ν) T := by rw [pT,map_smul,smul_eq_mul]
      _=_ := by rw [φ,nn,tRead]
  have sr : Mc.transpose=Mc := by
    ext i j
    simp only [Matrix.transpose_apply,axes]
    change B0 (J (eAxis j)) (J (eAxis i))=B0 (J (eAxis i)) (J (eAxis j))
    simp only [B0,the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression]
    rw [sy (J (eAxis j)) (J (eAxis i))]
    ring
  have unit0 : frameTwoEval Mc n.ofLp n.ofLp= -1 := by
    rw [φ,nn]
    exact (cmp ν ν).symm.trans unit
  let A := actualRankA actualFillingGraphTimeDirection (actualFillingGraphSlopeCovector p) 1
  have cols (i : Ix3) :
      A *ᵥ (eAxis i.succ).ofLp=(eAxis i.succ+p i • eAxis 0).ofLp := by
    ext k
    simp [A,actualRankA,Matrix.one_apply,Matrix.mulVec,dotProduct,Matrix.add_apply,rankTerm_slot,
      actualFillingGraphTimeDirection,actualFillingGraphSlopeCovector,Fin.succ_ne_zero,
      eAxis,Finset.sum_ite_eq,Finset.sum_ite_eq',ite_mul,mul_ite,mul_comm]
  have tan0 (i : Ix3) : frameTwoEval Mc n.ofLp (A *ᵥ (eAxis i.succ).ofLp)=0 := by
    rw [cols,φ,nn]
    obtain ⟨v,h⟩:=actualLeg i
    have ort : G ν (J (eAxis i.succ+p i • eAxis 0))=0 := by rw [h];exact orth v
    have cmpi := cmp ν (J (eAxis i.succ+p i • eAxis 0))
    rw [pOn i] at cmpi
    exact cmpi.symm.trans ort
  have lateral :=
    the_same_original_true_graph_shear_pays_its_actual_unit_normal_Killing_lapse_from_the_transverse_clock_leg_before_any_choice_of_sign
      Mc p n.ofLp t.ofLp sr nonsing unit0 tan0
  change -((actualFillingGraphShearedMetric Mc p)⁻¹ 0 0)*(-(G ν T))^2 =
      (fac*(t 0-∑i : Ix3,p i*t i.succ))^2
  conv_lhs => rw [phys,neg_sq,mul_pow]
  conv_rhs => rw [mul_pow,←lateral]
  ring

#print axioms the_actual_final_section_Killing_lapse_of_its_same_original_unit_normal_is_the_true_sheared_clock_leg_times_the_original_Ernst_factor
end
end EMClassification.Tod3.C30RSeatFlux
