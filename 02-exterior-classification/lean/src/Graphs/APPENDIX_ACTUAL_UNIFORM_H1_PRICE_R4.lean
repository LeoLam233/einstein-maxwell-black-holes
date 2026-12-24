import TOD4_GRAPH_APPENDIX_SAME_SIGNED_GAP_OSCILLATION_R3
import TOD6_HORIZON_MOSER_ACTUAL_INITIAL_FROM_WEAK_R3
import TOD6_HORIZON_LOG_VECTOR_DATA_MEASURABLE_R2

/-! The same local bounded gap has a uniform ordinary L² gradient.
Take the single positive regularizer τ=1 in the actual logarithmic
energy and undo the exact chain rule. This supplies the original
difference-quotient H¹ price independently of its Lipschitz norm. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators RealInnerProductSpace
noncomputable section

theorem actualGraph_local_gap_gradient_uniform
    {h c₀ M J₀ J₁ D₀ : ℝ} (hh : 0<h) (hc : 0<c₀)
    (hM : 0≤M) (hJ₀ : 0≤J₀) (hJ₁ : 0≤J₁) (hD : 0≤D₀) :
    ∃ E≥0,∀ (v : SpaceModel→ℝ) (P : ActualGraphPositiveGapData v h c₀ M J₀ J₁ D₀),
    (∫ x in horizonCenteredPhysicalCube h, ‖fderiv ℝ v x‖^2)≤(P.V+1)^2*E := by
  obtain ⟨K₀,_,hCore⟩ := horizon_moser_actual_initial_energy_from_log_weak
  let Q := horizonCenteredPhysicalCube h
  let μ := ActualGraphOscMeasure h
  let ν := (volume : Measure SpaceModel).restrict Q
  let e := c₀/2
  let a := 9*M
  let b := 3*J₀
  let c := 3*(J₀+J₁)^2/(2*c₀)+D₀
  let E := ((c+b+(4*a^2/e+b)*(2*K₀/(2*h-h))^2)*(μ univ).toReal)/(e/2)
  have he : 0<e := by dsimp [e]; positivity
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hc' : 0≤c := by dsimp [c]; positivity
  have he' : 0≤E := by dsimp [E]; positivity
  have hQ : MeasurableSet Q := by
    change MeasurableSet (Tod3.SpinCompactness.actualSpaceCubeEquiv ⁻¹'
      ((Ioc (-h/2) (-h/2+h) ×ˢ Ioc (-h/2) (-h/2+h)) ×ˢ Ioc (-h/2) (-h/2+h)))
    exact ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc).preimage
      Tod3.SpinCompactness.actualSpaceCubeEquiv.measurable
  have hQin := (horizon_centered_physical_cube_ball_bounds hh).2
  let _ : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure SpaceModel).restrict Q) univ<⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hQin).trans_lt (isCompact_closedBall (0:SpaceModel) h).measure_lt_top⟩
  refine ⟨E,he',?_⟩
  intro v P
  let z := fun x=>Real.log ((1+1)/(v x+1))
  let AD := fun x=>horizonWrittenAD (P.A x) (fderiv ℝ z x)
  let J := fun x=>horizonWrittenJ (P.b x) (v x) 1
  let B := fun x=>(∑ i,((AD x+J x) i+P.c x i)*fderiv ℝ z x (horizonWrittenBasis i))-
    P.d x*v x/(v x+1)
  have v₀ (x : SpaceModel) := (P.range x).1
  have vDiff := P.lip.ae_differentiableAt (μ:=(volume : Measure SpaceModel))
  obtain ⟨Cz,CW,MW,hz,hW,hWb⟩ :=
    horizon_log_shift_and_weight_are_admissible v P.lip P.range zero_lt_one zero_lt_one
  obtain ⟨hAd,hJm,hBm⟩ := horizon_log_vector_data_aemeasurable μ P.A P.b P.c P.d v z
    P.lip.continuous 1 P.measureA P.measureb P.measurec P.measured
  obtain ⟨hCo,hAcc,hBound⟩ := horizon_log_vector_data_aebounded μ P.A P.b P.c P.d v v₀
    (show 0<(1:ℝ) from zero_lt_one) (show 0<(1:ℝ) from zero_lt_one) hc hM hJ₀ hJ₁ hD
    (ae_restrict_of_ae vDiff) P.boundA P.boundb P.boundc P.boundd P.elliptic
  have hWk := horizon_actual_log_weak_test_on_ball P.A P.b P.c P.d v P.lip v₀
    (1:NNReal) zero_lt_one 1 zero_lt_one P.weak
  have hZ : (∫ x in Q, ‖fderiv ℝ z x‖^2)≤E :=
    hCore z hz hW hWb AD J B he ha hb hc' hh.le (by linarith only [hh]) Q hQ hQin
      hAd hJm hBm (hBound hz) hCo hAcc hWk
  have i (f : SpaceModel→ℝ) (L : NNReal) (hf : LipschitzWith L f) :
      Integrable (fun x=>‖fderiv ℝ f x‖^2) ν := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bound ((measurable_fderiv ℝ f).aestronglyMeasurable.norm.pow 2) ((L:ℝ)^2)
      (Eventually.of_forall (fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) _))
  have dZ : ∀ᵐ x ∂ν, ‖fderiv ℝ v x‖^2≤(P.V+1)^2*‖fderiv ℝ z x‖^2 := by
    filter_upwards [ae_restrict_of_ae (s:=Q) vDiff] with x hx
    have r : 0<v x+1 := by linarith only [v₀ x]
    have d : fderiv ℝ v x=(-(v x+1)) • fderiv ℝ z x := by
      ext y
      rw [smul_apply,smul_eq_mul,horizon_log_gradient hx r (by norm_num : (0:ℝ)<1+1)]
      field_simp [r.ne']
    rw [d,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos r,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.le
      (add_le_add (P.range x).2 le_rfl) _) (sq_nonneg _)
  have C := integral_mono_ae (i v P.C P.lip) ((i z Cz hz).const_mul ((P.V+1)^2)) dZ
  rw [integral_const_mul] at C
  exact C.trans (mul_le_mul_of_nonneg_left hZ (sq_nonneg _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_local_gap_gradient_uniform
