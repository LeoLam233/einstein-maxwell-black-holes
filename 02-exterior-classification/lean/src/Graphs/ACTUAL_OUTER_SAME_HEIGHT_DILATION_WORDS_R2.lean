import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4

/-! Genuine derivatives of the very same height on fixed
rescaled annuli. Each spatial word costs one factor of R;
the outer graphical height is divided by R. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

def actualGraphOuterDilation (b : SpaceModel) (R : ℝ) (x : SpaceModel) : SpaceModel :=
  b+R • x

theorem actualGraph_outer_affine_dilation_fderiv
    (b : SpaceModel) (R : ℝ) (x : SpaceModel) :
    HasFDerivAt (actualGraphOuterDilation b R) (R • ContinuousLinearMap.id ℝ SpaceModel) x := by
  change HasFDerivAt (fun y=>b+R • y) _ x
  exact ((hasFDerivAt_id x).const_smul R).const_add b

theorem actualGraph_same_smooth_height_words_regular
    (O : Set SpaceModel) (Oo : IsOpen O) (u : SpaceModel→ℝ)
    (C : ContDiffOn ℝ ∞ u O) (I : List Ix3) :
    ContDiffOn ℝ ∞ (actualGraphIteratedAxisDerivative I u) O := by
  induction I with
  | nil => exact C
  | cons i I ih =>
    exact (ih.fderiv_of_isOpen Oo (by simp)).clm_apply contDiffOn_const

theorem actualGraph_outer_same_height_axis_words_scale
    (b : SpaceModel) (R s : ℝ) (u : SpaceModel→ℝ) (O V : Set SpaceModel)
    (Oo : IsOpen O) (Vo : IsOpen V) (m : MapsTo (actualGraphOuterDilation b R) V O)
    (C : ContDiffOn ℝ ∞ u O) (I : List Ix3) :
    EqOn (actualGraphIteratedAxisDerivative I (fun y=>s*u (actualGraphOuterDilation b R y)))
      (fun y=>s*R^I.length*actualGraphIteratedAxisDerivative I u (actualGraphOuterDilation b R y)) V := by
  let A := actualGraphOuterDilation b R
  induction I with
  | nil => intro x _
           simp [actualGraphIteratedAxisDerivative]
  | cons i I ih =>
    intro y Y
    let v := actualGraphIteratedAxisDerivative I u
    have vd : DifferentiableAt ℝ v (A y) :=
      ((actualGraph_same_smooth_height_words_regular O Oo u C I).contDiffAt (Oo.mem_nhds (m Y))).differentiableAt (by simp)
    have E : actualGraphIteratedAxisDerivative I (fun q=>s*u (A q))=ᶠ[𝓝 y]
        (fun q=>s*R^I.length*v (A q)) := (Vo.eventually_mem Y).mono (fun q Q=>ih Q)
    have D := vd.hasFDerivAt.comp y (actualGraph_outer_affine_dilation_fderiv b R y)
    have D' := (D.const_mul (s*R^I.length)).fderiv
    change fderiv ℝ (fun q=>s*R^I.length*v (A q)) y=
      (s*R^I.length) • ((fderiv ℝ v (A y)).comp (R • ContinuousLinearMap.id ℝ SpaceModel)) at D'
    change fderiv ℝ (actualGraphIteratedAxisDerivative I (fun x=>s*u (A x))) y (endUnitAxis i)=
       s*R^(I.length+1)*fderiv ℝ v (A y) (endUnitAxis i)
    rw [E.fderiv_eq,D',_root_.smul_apply,ContinuousLinearMap.comp_apply,_root_.smul_apply,
      ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,smul_eq_mul,pow_succ]
    ring

theorem actualGraph_outer_same_height_rescaled_word_returns_original_price
    (b : SpaceModel) (R K : ℝ) (R₀ : 0<R) (u : SpaceModel→ℝ) (O V : Set SpaceModel)
    (Oo : IsOpen O) (Vo : IsOpen V) (m : MapsTo (actualGraphOuterDilation b R) V O)
    (C : ContDiffOn ℝ ∞ u O) (I : List Ix3) (x : SpaceModel) (X : x∈V)
    (P : |actualGraphIteratedAxisDerivative I
      (fun y=>R⁻¹*u (actualGraphOuterDilation b R y)) x|≤K/R) :
    R^I.length * |actualGraphIteratedAxisDerivative I u (actualGraphOuterDilation b R x)|≤K := by
  rw [actualGraph_outer_same_height_axis_words_scale b R R⁻¹ u O V Oo Vo m C I X,
    abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr R₀.le),abs_of_nonneg (pow_nonneg R₀.le _)] at P
  have q := (le_div_iff₀ R₀).mp P
  calc
    R^I.length * |actualGraphIteratedAxisDerivative I u (actualGraphOuterDilation b R x)|=
      ((R⁻¹*R^I.length)*|actualGraphIteratedAxisDerivative I u (actualGraphOuterDilation b R x)|)*R := by
      field_simp [R₀.ne']
    _≤K := q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_affine_dilation_fderiv
#print axioms EMClassification.Tod4.actualGraph_same_smooth_height_words_regular
#print axioms EMClassification.Tod4.actualGraph_outer_same_height_axis_words_scale
#print axioms EMClassification.Tod4.actualGraph_outer_same_height_rescaled_word_returns_original_price
