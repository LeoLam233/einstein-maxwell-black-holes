import TOD4_TOD5_S1_ACTUAL_THE_UNCHANGED_TRUE_NATIVE_PRODUCT_METRIC_RETAINS_BOTH_ACTUAL_PHYSICAL_SLOTS_AND_ITS_INVERSE_DERIVATIVE
import TOD4_TOD5_S1_ACTUAL_THE_SAME_SMOOTHED_HEIGHT_IN_A_TRUE_TEMPORAL_INVERSE_ROOM_GIVES_ITS_OWN_NEW_BAND_CROSSING_CLOCK_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The two written derivatives are genuinely inverse,
including on the actual causal velocity used by the DOC
relation. The inverse is taken in the same physical product,
not another chart whose center merely has the same projection. -/
theorem actualS1_true_written_inverse_recovers_the_same_physical_causal_vector
    (F : OpenPartialHomeomorph ActualS1NativeProductModel SpaceTimeModel)
    (x : SpaceTimeModel) (X : x∈F.target)
    (I : ContDiffAt ℝ ∞ F.symm x) (D : ContDiffAt ℝ ∞ F (F.symm x))
    (v : SpaceTimeModel) :
    fderiv ℝ F (F.symm x) (fderiv ℝ F.symm x v)=v := by
  have A := (D.differentiableAt (by simp)).hasFDerivAt.comp x
    (I.differentiableAt (by simp)).hasFDerivAt
  have E : F∘F.symm=ᶠ[𝓝 x]id := by
    filter_upwards [F.open_target.eventually_mem X] with y Y
    exact F.right_inv Y
  have eq := A.fderiv
  rw [E.fderiv_eq,(hasFDerivAt_id x).fderiv] at eq
  exact (congrArg (fun J : SpaceTimeModel→L[ℝ]SpaceTimeModel=>J v) eq).symm

set_option maxHeartbeats 3800000 in
/-- Strict positivity of the finite blend on the cone at its
own final height yields a genuine DOC crossing clock. The
comparison frame is exactly the literal future clock column
of the same physical product. -/
theorem _root_.EMClassification.ClassificationInput.actualS1_true_blended_graph_margin_yields_the_original_strict_local_crossing_clock
    (H : ClassificationInput (M:=M) (S:=S)) (W : Set H.outside) (Wo : IsOpen W)
    (hBand : H.outside→ℝ) (z : H.outside) (zW : z∈W) (zero : hBand z=0) (m : M)
    (F : OpenPartialHomeomorph ActualS1NativeProductModel SpaceTimeModel) (h : SpaceModel→ℝ) :
    let E := extChartAt STModel m
    let x := E z.val
    let q := F.symm x
    let G := coordTensor H.g m
    let V := writtenTime H.timeDirection m
    let g := actualS1NativeProductMetric G F
    z.val∈E.source → x∈F.target → ContDiffAt ℝ ∞ F.symm x → ContDiffAt ℝ ∞ F q →
    ContDiffAt ℝ ∞ h q.2 → ChartTimelike G V x (fderiv ℝ F q (1,0)) →
    (∀ᶠ y in 𝓝 z,hBand y=(F.symm (E y.val)).1-h (F.symm (E y.val)).2) →
    (∃ a>0,∀ v : ActualS1NativeProductModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→
      a≤v.1-fderiv ℝ h q.2 v.2) →
    ActualS1LocalPhysicalSideClock H (W∩{y|hBand y<0}) (W∩{y|0<hBand y}) z := by
  intro E x q G V g zE xF IF DF Sh T ES A
  obtain ⟨a,a0,margin⟩ := A
  apply H.actualS1_the_same_smoothed_height_in_a_true_temporal_inverse_room_gives_its_own_new_band_crossing_clock
    W Wo hBand z zW zero m F h zE xF IF Sh ES
  intro v C
  let w : ActualS1NativeProductModel := fderiv ℝ F.symm x v
  have FW : fderiv ℝ F q w=v :=
    actualS1_true_written_inverse_recovers_the_same_physical_causal_vector F x xF IF DF v
  have v0 : v≠0 := by
    intro B
    have Z := C.2
    rw [B,map_zero,_root_.zero_apply] at Z
    exact (lt_irrefl _ Z)
  have w0 : w≠0 := by
    intro B
    rw [B,map_zero] at FW
    exact v0 FW.symm
  have X : x∈E.target := E.map_source zE
  have cone : ChartCone G E.target V :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
      H.timelike_direction m Subset.rfl
  have eq : F q=x := F.right_inv xF
  have A₁ : g q w w≤0 := by
    change chartB G (F q) (fderiv ℝ F q w) (fderiv ℝ F q w)≤0
    rw [eq,FW]
    exact C.1
  have A₂ : g q w (1,0)<0 := by
    change chartB G (F q) (fderiv ℝ F q w) (fderiv ℝ F q (1,0))<0
    rw [eq,FW]
    exact cone.future_pair X C T
  let b := ‖w‖⁻¹
  have b0 : 0<b := inv_pos.mpr (norm_pos_iff.mpr w0)
  have B : ‖b•w‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos b0,inv_mul_cancel₀ (norm_pos_iff.mpr w0).ne']
  have c : g q (b•w) (b•w)≤0 := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos b0.le (mul_nonpos_of_nonneg_of_nonpos b0.le A₁)
  have s : g q (b•w) (1,0)≤0 := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos b0.le A₂.le
  have E' := a0.trans_le (margin (b•w) B c s)
  change 0<b*w.1-fderiv ℝ h q.2 (b•w.2) at E'
  rw [map_smul,smul_eq_mul,←mul_sub] at E'
  exact pos_of_mul_pos_right E' b0.le

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_written_inverse_recovers_the_same_physical_causal_vector
#print axioms EMClassification.ClassificationInput.actualS1_true_blended_graph_margin_yields_the_original_strict_local_crossing_clock
