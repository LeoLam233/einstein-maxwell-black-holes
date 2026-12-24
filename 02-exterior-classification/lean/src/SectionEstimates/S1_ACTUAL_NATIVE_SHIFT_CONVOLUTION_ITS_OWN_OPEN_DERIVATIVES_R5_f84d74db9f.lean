import TOD4_TOD5_S1_ACTUAL_ONE_SIDED_WEAK_HEIGHT_HAS_A_BOUNDED_REAL_EXTENSION_WITH_UNCHANGED_INWARD_CONORMAL_R2
import TOD4_TOD5_S1_ACTUAL_TRUE_REGULAR_VISIBLE_GAP_PAYS_ITS_OWN_INWARD_SAMPLING_ON_THE_UNCHANGED_NATIVE_SCREEN_R3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

def actualS1NativeShiftAverage (u κ : SpaceModel→ℝ) (a : SpaceModel) (x : SpaceModel) : ℝ :=
  ∫ y : SpaceModel,κ y*u (x+a-y)

set_option maxHeartbeats 3400000 in
/-- A fixed shift in the very same native chart is enough for
the mollifier. The bounded integration representative agrees
with the old height on the real closed-visible patch, and the
conormal formula differentiates the old height itself at all
sample points, not a putative extension through the horizon. -/
theorem actualS1_native_shift_mollifier_keeps_the_exact_weak_height_at_its_own_interior_sample_derivatives
    (u κ : SpaceModel→ℝ) (s : Set SpaceModel) (a : SpaceModel) (ε M : ℝ)
    {L : NNReal} (M₀ : 0≤M) (Lip : LipschitzOnWith L u s) (bound : ∀ z∈s,|u z|≤M)
    (K : ContDiff ℝ ∞ κ) (KC : HasCompactSupport κ)
    (pos : ∀ y,0≤κ y) (mass : (∫ y : SpaceModel,κ y)=1)
    (supp : ∀ y,ε<‖y‖→κ y=0) :
    ∃ U : SpaceModel→ℝ,LipschitzWith L U∧EqOn U u s∧
      ContDiff ℝ ∞ (actualS1NativeShiftAverage U κ a)∧
      ∀ x∈s,(∀ y,‖y‖≤ε→x+a-y∈interior s)→
        let w := actualS1NativeShiftAverage U κ a
        (∀ᵐ y ∂(volume : Measure SpaceModel),κ y≠0→DifferentiableAt ℝ u (x+a-y))∧
        Integrable (fun y : SpaceModel=>κ y • fderiv ℝ u (x+a-y))∧
        HasFDerivAt w (∫ y,κ y • fderiv ℝ u (x+a-y)) x∧
        |w x-u x|≤(L:ℝ)*(‖a‖+ε) := by
  obtain ⟨U,UL,UE,UB,UD,UA⟩ :=
    actualS1_bounded_extension_of_the_very_same_visible_weak_height u s M M₀ Lip bound
  have ki : Integrable κ := K.continuous.integrable_of_hasCompactSupport KC
  have smooth : ContDiff ℝ ∞ (actualS1NativeShiftAverage U κ a) :=
    (KC.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      K UL.continuous.locallyIntegrable).comp (contDiff_id.add contDiff_const)
  refine ⟨U,UL,UE,smooth,?_⟩
  intro x X inside w
  let c := x+a
  let F := fun y : SpaceModel=>κ y • fderiv ℝ U (c-y)
  let G := fun y : SpaceModel=>κ y • fderiv ℝ u (c-y)
  have run := MeasureTheory.Measure.measurePreserving_sub_left (volume : Measure SpaceModel) c
  have A : ∀ᵐ y ∂(volume : Measure SpaceModel),DifferentiableAt ℝ U (c-y) := by
    apply ae_of_ae_map run.measurable.aemeasurable
    rw [run.map_eq]
    exact UL.ae_differentiableAt
  have FM : AEStronglyMeasurable F volume := ki.aestronglyMeasurable.smul
    ((measurable_fderiv ℝ U).comp run.measurable).aestronglyMeasurable
  have FI : Integrable F volume := by
    apply (ki.norm.mul_const (L:ℝ)).mono' FM
    apply Eventually.of_forall
    intro y
    change ‖κ y • fderiv ℝ U (c-y)‖≤‖κ y‖*(L:ℝ)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ UL) (norm_nonneg _)
  have fit (y : SpaceModel) (Y : κ y≠0) : c-y∈interior s :=
    inside y (le_of_not_gt fun B=>Y (supp y B))
  have aeFG : F=ᵐ[volume]G := Eventually.of_forall (fun y=>by
    change κ y • fderiv ℝ U (c-y)=κ y • fderiv ℝ u (c-y)
    by_cases Y : κ y=0
    · simp only [Y,zero_smul]
    · rw [UD _ (fit y Y)])
  have d : HasFDerivAt (fun z : SpaceModel=>∫ y : SpaceModel,κ y*U (z-y)) (∫ y,F y) (x+a) :=
    horizon_mollify_fderiv U κ UL ki c UB A FM
  have da : HasFDerivAt (fun z : SpaceModel=>z+a) (ContinuousLinearMap.id ℝ SpaceModel) x :=
    (hasFDerivAt_id x).add_const a
  have D : HasFDerivAt w (∫ y,F y) x := by
    change HasFDerivAt (fun z : SpaceModel=>∫ y : SpaceModel,κ y*U (z+a-y)) (∫ y,F y) x
    exact (d.comp x da).congr_fderiv (ContinuousLinearMap.comp_id (∫ y,F y))
  have price : |w x-u x|≤(L:ℝ)*(‖a‖+ε) := by
    let R := (L:ℝ)*(‖a‖+ε)
    let Q := fun y : SpaceModel=>κ y*(U (c-y)-U x)
    have J : Integrable (fun y : SpaceModel=>κ y*U (c-y)) := by
      have P := horizonScaledMollification_integrable_section U κ UL.continuous KC K.continuous 1 c
      simpa only [one_smul,mul_comm] using P
    have QI : Integrable Q := by
      convert J.sub (ki.mul_const (U x)) using 1
      funext y
      exact mul_sub _ _ _
    have qeq : (∫ y,Q y)=w x-U x := by
      unfold Q
      simp only [mul_sub]
      rw [integral_sub J (ki.mul_const _),integral_mul_const,mass,one_mul]
      rfl
    have qB (y : SpaceModel) : |Q y|≤R*κ y := by
      by_cases Y : ε<‖y‖
      · simp [Q,supp y Y]
      · have P : ‖(c-y)-x‖≤‖a‖+ε := by
          rw [show (c-y)-x=a-y by dsimp [c]; abel]
          exact (norm_sub_le _ _).trans (add_le_add_right (le_of_not_gt Y) _)
        have B := UL.dist_le_mul (c-y) x
        rw [Real.dist_eq,dist_eq_norm] at B
        rw [show Q y=κ y*(U (c-y)-U x) from rfl,abs_mul,abs_of_nonneg (pos y),mul_comm R]
        exact mul_le_mul_of_nonneg_left (B.trans (mul_le_mul_of_nonneg_left P L.property)) (pos y)
    rw [←UE X,←qeq]
    calc
      _≤∫ y,|Q y| := abs_integral_le_integral_abs
      _≤∫ y,R*κ y := integral_mono QI.abs (ki.const_mul _) qB
      _=R := by rw [integral_const_mul,mass,mul_one]
  refine ⟨A.mono (fun y Y hy=>UA _ (fit y hy) Y),FI.congr aeFG,
    D.congr_fderiv (integral_congr_ae aeFG),price⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_shift_mollifier_keeps_the_exact_weak_height_at_its_own_interior_sample_derivatives
