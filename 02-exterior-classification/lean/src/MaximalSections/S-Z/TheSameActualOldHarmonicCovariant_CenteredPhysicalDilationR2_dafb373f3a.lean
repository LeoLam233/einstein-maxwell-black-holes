import C30RSeatEndsTheSameUntruncatedPhysicalHarmonicReceiptSuppliesOneActualMetricMaxwellAndTwistJetStateWithTheTwoDifferentAFWordWeightsR2
import TOD4_GRAPH_ACTUAL_OUTER_SAME_HEIGHT_DILATION_WORDS_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem actual_old_harmonic_axis_words_are_the_same_written_words (I:List Ix3)(u:SpaceModel→ℝ):
    restTrueCartesianIterated I u=actualGraphIteratedAxisDerivative I u:=by
  induction I with
  | nil=>rfl
  | cons i I ih=>
    unfold restTrueCartesianIterated actualGraphIteratedAxisDerivative
    rw [ih]
    rfl

/-- Recenter the same harmonic Cartesian end by the fixed physical
scale |q|/128. Every point in its buffered spatial receiver belongs
to that same actual exterior. A genuine rescaled metric-error word
has the linear 1/|q| price, including words with two or more legs. -/
theorem c30rTod5_the_identical_old_ADM_harmonic_covariant_metric_has_a_linear_error_in_every_true_word_of_its_actual_centered_dilation
    {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ)(D:RestActualOriginalPhysicalEndReceipt H τ)
    (i j:Ix4)(I:List Ix3):
    let R:=max D.productRadius D.cutRadius
    let K:=D.A.toPhysicalChart
    let w:=fun x:SpaceModel=>K.metric (restTimeWrittenSlice τ x) i j-originalRestFlatMetric i j
    ∃S≥1,∃A≥0,∀q:SpaceModel,S<‖q‖→
      let ε:=‖q‖/128
      ∀y∈ball (0:SpaceModel) 64,
        R<‖actualGraphOuterDilation q ε y‖ ∧
        |restTrueCartesianIterated I (w∘actualGraphOuterDilation q ε) y|≤A/‖q‖:=by
  intro R K w
  have p:=the_actual_harmonic_receipt_produces_the_full_smooth_metric_and_Ernst_word_prices_and_the_faster_actual_mixed_row_on_one_and_the_same_uncut_exterior H τ D
  let f:=physicalHarmonicEndFieldBook H τ D
  let ell:AFPhysicalHarmonicSlots:=some (Sum.inl (i,j))
  have ww:(fun x:SpaceModel=>f x ell)=w:=by
    funext x
    have a:=congrArg (fun z:Matrix Ix4 Ix4 ℝ=>z i j) (p.2.2.2.1 x)
    change originalRestFlatMetric i j+f x ell=K.metric (restTimeWrittenSlice τ x) i j at a
    change f x ell=K.metric (restTimeWrittenSlice τ x) i j-originalRestFlatMetric i j
    linarith only [a]
  let O:=restActualExteriorOpen R
  have Oo:IsOpen O:=rest_actual_exterior_isOpen R
  have wS:ContDiffOn ℝ ∞ w O:=ww ▸ (contDiffOn_pi.mp p.1 ell)
  have rates:actualOuterAllCartesianWeightedRates w 1 actualOuterPureWeight:=ww ▸ p.2.1 ell
  obtain ⟨r,r₁,A,A₀,word⟩:=rates I
  let L:=max r R
  let S:=2*L
  have L₁:1≤L:=r₁.trans (le_max_left _ _)
  refine ⟨S,by dsimp [S];linarith only [L₁],2*A,by positivity,?_⟩
  intro q qS ε
  let V:=ball (0:SpaceModel) 64
  have qp:0<‖q‖:=(show 0<S by dsimp [S];linarith only [L₁]).trans qS
  have ep:0<ε:=div_pos qp (by norm_num)
  have gap (y:SpaceModel)(Y:y∈V):‖q‖/2<‖actualGraphOuterDilation q ε y‖:=by
    have yn:‖y‖<(64:ℝ):=by simpa only [V,mem_ball,dist_zero_right] using Y
    have out:‖q‖≤‖actualGraphOuterDilation q ε y‖+ε*‖y‖:=by
      calc
        ‖q‖=‖actualGraphOuterDilation q ε y-ε • y‖:=by
          rw [actualGraphOuterDilation,add_sub_cancel_right]
        _≤_:=by simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos ep] using
          norm_sub_le (actualGraphOuterDilation q ε y) (ε • y)
    have delta:ε*‖y‖<‖q‖/2:=calc
      _<ε*64:=mul_lt_mul_of_pos_left yn ep
      _=_:=by dsimp [ε];ring
    linarith only [out,delta]
  have X (y:SpaceModel)(Y:y∈V):L<‖actualGraphOuterDilation q ε y‖:=by
    exact (show L<‖q‖/2 by dsimp [S] at qS;linarith only [qS]).trans (gap y Y)
  have m:MapsTo (actualGraphOuterDilation q ε) V O:=fun y Y=>(le_max_right r R).trans_lt (X y Y)
  intro y Y
  let x:=actualGraphOuterDilation q ε y
  have xp:0<‖x‖:=(zero_lt_one.trans_le L₁).trans (X y Y)
  have rx:r<‖x‖:=(le_max_left r R).trans_lt (X y Y)
  have clock:=actualGraph_outer_same_height_axis_words_scale q ε 1 w O V Oo isOpen_ball m wS I Y
  have clock':restTrueCartesianIterated I (w∘actualGraphOuterDilation q ε) y=
      ε^I.length*restTrueCartesianIterated I w x:=by
    simp only [actual_old_harmonic_axis_words_are_the_same_written_words]
    change actualGraphIteratedAxisDerivative I (fun y=>w (actualGraphOuterDilation q ε y)) y=_
    simpa only [one_mul,x] using clock
  have Bword:|restTrueCartesianIterated I w x|≤A/‖x‖^(I.length+1):=by
    simpa only [actualOuterPureWeight,mul_one] using word x rx
  have εle:ε≤‖x‖:=by
    have :ε≤‖q‖/2:=by dsimp [ε];linarith only [qp]
    exact this.trans (gap y Y).le
  have Apos:0≤A/‖x‖^(I.length+1):=div_nonneg A₀ (pow_nonneg xp.le _)
  have ar:A/‖x‖≤2*A/‖q‖:=by
    have s:0<‖q‖/2:=half_pos qp
    calc
      _≤A/(‖q‖/2):=div_le_div_of_nonneg_left A₀ s (gap y Y).le
      _=_:=by field_simp [qp.ne']
  refine ⟨m Y,?_⟩
  rw [clock',abs_mul,abs_of_nonneg (pow_nonneg ep.le _)]
  calc
    _≤ε^I.length*(A/‖x‖^(I.length+1)):=mul_le_mul_of_nonneg_left Bword (pow_nonneg ep.le _)
    _≤‖x‖^I.length*(A/‖x‖^(I.length+1)):=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ep.le εle _) Apos
    _=A/‖x‖:=by rw [pow_succ];field_simp [xp.ne']
    _≤_:=ar

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_identical_old_ADM_harmonic_covariant_metric_has_a_linear_error_in_every_true_word_of_its_actual_centered_dilation
