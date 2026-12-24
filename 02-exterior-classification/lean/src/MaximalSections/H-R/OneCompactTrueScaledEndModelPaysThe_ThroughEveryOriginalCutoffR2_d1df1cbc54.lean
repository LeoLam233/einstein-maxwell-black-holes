import C30RTod5TheActualCorotatingScaledFramePaysTheSameTwoNativeRelativeAnnularDriftPricesR3

namespace EMClassification.Tod4
open Set Function Matrix Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

private abbrev SwitchMatrix := C30RTod5AnnulusTensor

private def switchTemporalMatrices : Set SwitchMatrix :=
  (fun A : SwitchMatrix=>A.det) ⁻¹' Iio (0:ℝ) ∩
  (fun A : SwitchMatrix=>(actualFillingAdaptedSpatialMetric A).det) ⁻¹' Ioi (0:ℝ)

private theorem switchTemporalMatrices_open : IsOpen switchTemporalMatrices := by
  have H : Continuous (fun A : SwitchMatrix=>actualFillingAdaptedSpatialMetric A) := by
    unfold actualFillingAdaptedSpatialMetric
    fun_prop
  have D : Continuous (fun A : SwitchMatrix=>A.det) := by fun_prop
  have B : Continuous (fun A : Matrix Ix3 Ix3 ℝ=>A.det) := by fun_prop
  exact (isOpen_Iio.preimage D).inter (isOpen_Ioi.preimage (B.comp H))

private theorem switchTemporalMatrices_iff (A : SwitchMatrix) :
    A∈switchTemporalMatrices ↔ A.det<0∧(A⁻¹) 0 0<0 := by
  change (A.det<0∧0<(actualFillingAdaptedSpatialMetric A).det) ↔ A.det<0∧(A⁻¹) 0 0<0
  constructor
  · rintro ⟨D,H⟩
    refine ⟨D,?_⟩
    rw [actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr D.ne)] at H
    by_contra! n
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos n D.le)) H
  · rintro ⟨D,T⟩
    refine ⟨D,?_⟩
    rw [actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr D.ne)]
    exact mul_pos_of_neg_of_neg T D

private theorem switchTemporalGramAndShift_continuous :
    ContinuousOn c30rTod5NativeTemporalEndSquaredLapse switchTemporalMatrices ∧
    (∀ i j : Ix3,ContinuousOn (fun A=>actualFillingAdaptedSpatialMetric A i j) switchTemporalMatrices) ∧
    ∀ i : Ix3,ContinuousOn (fun A=>actualFillingReadOriginalADMShift A i) switchTemporalMatrices := by
  let I (i j : Ix4) : SwitchMatrix→L[ℝ]ℝ :=
    (ContinuousLinearMap.proj j : (Ix4→ℝ)→L[ℝ]ℝ).comp (ContinuousLinearMap.proj i)
  have coord (i j : Ix4) :
      ContDiffOn ℝ ∞ (fun A : SwitchMatrix=>A i j) switchTemporalMatrices :=
    ((I i j).contDiff : ContDiff ℝ ∞ (I i j)).contDiffOn
  obtain ⟨a,h,z⟩ := c30rTod5_native_temporal_end_lapse_square_spatial_gram_and_shift_are_smooth_from_the_same_metric
    switchTemporalMatrices (id : SwitchMatrix→SwitchMatrix) coord
    (fun A P=>((switchTemporalMatrices_iff A).mp P).1.ne)
    (fun A P=>((switchTemporalMatrices_iff A).mp P).2)
  exact ⟨a.continuousOn,fun i j=>(h i j).continuousOn,fun i=>(z i).continuousOn⟩

private def switchDifference (A N : SwitchMatrix) : Ix3→ℝ :=
  actualFillingReadOriginalADMShift A-actualFillingReadOriginalADMShift N

private def switchSlack (ε : ℝ) (A N : SwitchMatrix) : ℝ :=
  ε*c30rTod5NativeTemporalEndSquaredLapse A-
    spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric A) (switchDifference A N)

private theorem switchSlackSame_positive (ε : ℝ) (εP : 0<ε)
    (A : SwitchMatrix) (At : (A⁻¹) 0 0<0) :
    0<switchSlack ε A A := by
  have z : switchDifference A A=0 := sub_self _
  have q (h : Matrix Ix3 Ix3 ℝ) : spinPhysicalQuadratic h (0 : Ix3→ℝ)=0 := by
    simp only [spinPhysicalQuadratic,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  rw [switchSlack,z,q,sub_zero]
  exact mul_pos εP (neg_pos.mpr (inv_lt_zero.mpr At))

private theorem switchSlack_bothDirections_continuous (ε : ℝ) :
    let U := switchTemporalMatrices ×ˢ switchTemporalMatrices
    ContinuousOn (fun p : SwitchMatrix×SwitchMatrix=>switchSlack ε p.1 p.2) U ∧
    ContinuousOn (fun p : SwitchMatrix×SwitchMatrix=>switchSlack ε p.2 p.1) U := by
  intro U
  have mF : MapsTo Prod.fst U switchTemporalMatrices := fun _ h=>h.1
  have mG : MapsTo Prod.snd U switchTemporalMatrices := fun _ h=>h.2
  obtain ⟨a,h,z⟩ := switchTemporalGramAndShift_continuous
  have L (f g : SwitchMatrix×SwitchMatrix→SwitchMatrix)
      (fC : Continuous f) (gC : Continuous g)
      (fU : MapsTo f U switchTemporalMatrices) (gU : MapsTo g U switchTemporalMatrices) :
      ContinuousOn (fun p=>switchSlack ε (f p) (g p)) U := by
    have d (i : Ix3) : ContinuousOn (fun p=>switchDifference (f p) (g p) i) U :=
      ((z i).comp fC.continuousOn fU).sub ((z i).comp gC.continuousOn gU)
    have quad : ContinuousOn
        (fun p=>spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric (f p)) (switchDifference (f p) (g p))) U := by
      unfold spinPhysicalQuadratic
      apply continuousOn_finsetSum
      intro i _
      apply continuousOn_finsetSum
      intro j _
      exact (((h i j).comp fC.continuousOn fU).mul (d i)).mul (d j)
    exact (continuousOn_const.mul (a.comp fC.continuousOn fU)).sub quad
  exact ⟨L Prod.fst Prod.snd continuous_fst continuous_snd mF mG,
    L Prod.snd Prod.fst continuous_snd continuous_fst mG mF⟩

/-- Each common compact limiting temporal model supplies a uniform
radius of comparison for the TWO relative drift prices. This uses
openness at zero relative drift on the real pair of spatial Grams,
not any lower bound on unscaled lapse squares along a receding end. -/
theorem c30rTod5_the_same_compact_scaled_limit_controls_both_actual_endpoint_relative_shift_squares
    {Y : Type*} [TopologicalSpace Y] (K : Set Y) (KC : IsCompact K)
    (P : Y→C30RTod5AnnulusTensor) (PC : ContinuousOn P K)
    (model : ∀ y∈K,(P y).det<0 ∧ ((P y)⁻¹) 0 0<0)
    (ε : ℝ) (εP : 0<ε) :
    ∃ δ>0,∀ y∈K,∀ A N : C30RTod5AnnulusTensor,dist A (P y)<δ→dist N (P y)<δ→
      let d := actualFillingReadOriginalADMShift A-actualFillingReadOriginalADMShift N
      A.det<0∧N.det<0∧(A⁻¹) 0 0<0∧(N⁻¹) 0 0<0∧
      spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric A) d<ε*c30rTod5NativeTemporalEndSquaredLapse A∧
      spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric N) d<ε*c30rTod5NativeTemporalEndSquaredLapse N := by
  let E := C30RTod5AnnulusTensor×C30RTod5AnnulusTensor
  let U : Set E := switchTemporalMatrices ×ˢ switchTemporalMatrices
  let F (W : E) : ℝ := switchSlack ε W.1 W.2
  let G (W : E) : ℝ := switchSlack ε W.2 W.1
  let V := (U∩F ⁻¹' Ioi (0:ℝ))∩(U∩G ⁻¹' Ioi (0:ℝ))
  have Uo : IsOpen U := switchTemporalMatrices_open.prod switchTemporalMatrices_open
  have fC : ContinuousOn F U := (switchSlack_bothDirections_continuous ε).1
  have gC : ContinuousOn G U := (switchSlack_bothDirections_continuous ε).2
  have Vo : IsOpen V :=
    (fC.isOpen_inter_preimage Uo isOpen_Ioi).inter (gC.isOpen_inter_preimage Uo isOpen_Ioi)
  let i (y : Y) : E := (P y,P y)
  have iC : ContinuousOn i K := PC.prodMk PC
  have iV : i '' K⊆V := by
    rintro _ ⟨y,Yp,rfl⟩
    have AP : P y∈switchTemporalMatrices := (switchTemporalMatrices_iff _).mpr (model y Yp)
    have U' : i y∈U := ⟨AP,AP⟩
    have Q : 0<switchSlack ε (P y) (P y) := switchSlackSame_positive ε εP _ (model y Yp).2
    exact ⟨⟨U',Q⟩,⟨U',Q⟩⟩
  obtain ⟨δ,δP,margin⟩ := (KC.image_of_continuousOn iC).exists_thickening_subset_open Vo iV
  refine ⟨δ,δP,?_⟩
  intro y Yq A N Aδ Nδ d
  have E' : dist (A,N) (i y)<δ := by rw [Prod.dist_eq]; exact max_lt Aδ Nδ
  have V' : (A,N)∈V :=
    margin (ball_subset_thickening (mem_image_of_mem i Yq) δ (mem_ball.mpr E'))
  have U' : (A,N)∈U := V'.1.1
  obtain ⟨aD,aT⟩ := (switchTemporalMatrices_iff A).mp U'.1
  obtain ⟨nD,nT⟩ := (switchTemporalMatrices_iff N).mp U'.2
  have pF : 0<switchSlack ε A N := V'.1.2
  have pG : 0<switchSlack ε N A := V'.2.2
  have S : switchDifference N A= -d := by
    change actualFillingReadOriginalADMShift N-actualFillingReadOriginalADMShift A=
      -(actualFillingReadOriginalADMShift A-actualFillingReadOriginalADMShift N)
    exact (neg_sub _ _).symm
  have sign (h : Matrix Ix3 Ix3 ℝ) (v : Ix3→ℝ) : spinPhysicalQuadratic h (-v)=spinPhysicalQuadratic h v := by
    simp only [spinPhysicalQuadratic,Pi.neg_apply,mul_neg,neg_mul,neg_neg]
  unfold switchSlack at pF pG
  rw [S,sign] at pG
  exact ⟨aD,nD,aT,nT,sub_pos.mp pF,sub_pos.mp pG⟩

/-- The sole perturbative input is closeness of the actual original
two temporal tensors in the SAME normalized rotating end frame.
The actual native cutoff then preserves its literal model travel
direction, even if the native lapse collapses and the physical
Killing column is spacelike. The statement does not use different
interpolation or a metric independently assigned to the end. -/
theorem c30rTod5_the_original_filling_cutoff_has_its_actual_model_phase_from_the_same_scaled_end_closeness
    {Y : Type*} [TopologicalSpace Y] (K : Set Y) (KC : IsCompact K)
    (P : Y→C30RTod5AnnulusTensor) (PC : ContinuousOn P K)
    (model : ∀ y∈K,(P y).det<0∧((P y)⁻¹) 0 0<0) :
    ∃ δ>0,∀ y∈K,∀ (G M A N J : C30RTod5AnnulusTensor) (c χ : ℝ),χ∈Icc (0:ℝ) 1→
      c≠0→IsUnit J.det→A=J.transpose*G*J→N=J.transpose*M*J→
      J 0 0=c→(∀ j : Ix3,J 0 j.succ=0)→dist A (P y)<δ→dist N (P y)<δ→
      let u : SpaceTimeModel := WithLp.toLp 2 (Fin.cases (1:ℝ) (-actualFillingReadOriginalADMShift M))
      actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G M χ) u u<0 := by
  let ε : ℝ := 1/2
  have ep : 0<ε := by norm_num [ε]
  obtain ⟨δ,δP,Q⟩ :=
    c30rTod5_the_same_compact_scaled_limit_controls_both_actual_endpoint_relative_shift_squares
      K KC P PC model ε ep
  refine ⟨δ,δP,?_⟩
  intro y Yq G M A N J c χ χI c0 Ju EG EM t x Dg Dm u
  obtain ⟨aD,nD,aT,nT,gp,mp⟩ := Q y Yq A N Dg Dm
  have GG : IsUnit G.det := by
    apply isUnit_iff_ne_zero.mpr
    intro B
    rw [EG,Matrix.det_mul,Matrix.det_mul,B,mul_zero,zero_mul] at aD
    exact lt_irrefl _ aD
  have MM : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    intro B
    rw [EM,Matrix.det_mul,Matrix.det_mul,B,mul_zero,zero_mul] at nD
    exact lt_irrefl _ nD
  have AA := isUnit_iff_ne_zero.mpr aD.ne
  have NN := isUnit_iff_ne_zero.mpr nD.ne
  have g := (c30rTod5_the_actual_radial_and_angular_scaled_chart_preserves_temporality_with_its_true_time_unit
    G A J c c0 GG AA Ju EG t x).2.mpr aT
  have m := (c30rTod5_the_actual_radial_and_angular_scaled_chart_preserves_temporality_with_its_true_time_unit
    M N J c c0 MM NN Ju EM t x).2.mpr nT
  obtain ⟨rG,rM⟩ :=
    c30rTod5_the_two_real_annular_drift_prices_have_no_extra_loss_in_the_actual_corotating_scaled_frame
      G M A N J c c0 GG MM AA NN Ju EG EM t x g m ε
  exact (c30rTod5_the_same_filled_switch_pays_its_exact_corotating_tangent_from_the_actual_relative_drift_price
    G M χ ε χI ep.le (by norm_num [ε]) (neg_pos.mpr (inv_lt_zero.mpr g)) (neg_pos.mpr (inv_lt_zero.mpr m))
    (rG.mp gp.le) (rM.mp mp.le)).2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_compact_scaled_limit_controls_both_actual_endpoint_relative_shift_squares
#print axioms EMClassification.Tod4.c30rTod5_the_original_filling_cutoff_has_its_actual_model_phase_from_the_same_scaled_end_closeness
