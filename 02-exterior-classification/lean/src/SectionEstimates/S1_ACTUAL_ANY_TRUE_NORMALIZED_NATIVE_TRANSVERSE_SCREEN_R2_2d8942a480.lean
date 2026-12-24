import TOD4_TOD5_S1_ACTUAL_SELECTED_CORNER_BUILD_NATIVE_NORMALIZED_PRODUCT_FRAME_R3_B
import TOD4_TOD5_S1_ACTUAL_TRUE_TEMPORAL_VERTICAL_FLOW_AND_ONE_TRANSVERSE_PHYSICAL_SCREEN_SUPPLY_AN_ACTUAL_PRODUCT_CHART

open Set Filter Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- At any actual native physical point the very same nonzero
timelike vertical has a spacelike affine screen transverse to it.
The screen and its normalization come from the original Lorentz
tensor, not a Euclidean replacement of that tensor. -/
theorem ClassificationInput.actualS1_any_original_true_timelike_vertical_owns_a_native_spacelike_transverse_screen
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z v : SpaceTimeModel)
    (Z : z∈(extChartAt STModel p).target) (T : chartB (coordTensor H.g p) z v v<0) :
    ∃ J : SpaceModel→L[ℝ]SpaceTimeModel,Injective J ∧ v∉LinearMap.range J.toLinearMap ∧
      ∀ u w : SpaceModel,chartB (coordTensor H.g p) z (J u) (J w)=inner ℝ u w := by
  let B := chartB (coordTensor H.g p) z
  let I := ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  have zz : (0:SpaceTimeModel)+I z∈(extChartAt STModel p).target := by
    simpa only [I,ContinuousLinearEquiv.refl_apply,zero_add] using Z
  obtain ⟨F,R⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p 0 z I zz
  have read (u w : SpaceTimeModel) : B u w= -(F u 0*F w 0)+∑ j : Ix3,F u j.succ*F w j.succ := by
    have A := R u w
    rw [nullFluxBoxMetric_bilinear] at A
    simpa only [I,ContinuousLinearEquiv.refl_apply,zero_add] using A
  obtain ⟨G,⟨C0,CG⟩,GR⟩ := ConverseGlue.actualS1_corner_lorentz_normal_form_keeps_given_written_vertical B F read v T
  let e := fluxBoxFrame 1 (by norm_num)
  let A := e.trans G.symm
  let J₀ : SpaceModel→L[ℝ](ℝ×SpaceModel) := (0:SpaceModel→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ SpaceModel)
  let J := A.toContinuousLinearMap.comp J₀
  have Ju (u : SpaceModel) : J u=A (0,u) := rfl
  have Ji : Injective J := by
    intro x y P
    exact congrArg Prod.snd (A.injective ((Ju x).symm.trans (P.trans (Ju y))))
  have Jv : v∉LinearMap.range J.toLinearMap := by
    rintro ⟨x,E⟩
    change J x=v at E
    rw [Ju] at E
    have Q : G v=e (0,x) := by rw [←E]; exact G.apply_symm_apply _
    have q := congrArg (fun w : SpaceTimeModel=>w 0) Q
    change G v 0=1*(0:ℝ) at q
    rw [mul_zero] at q
    exact C0.ne' q
  refine ⟨J,Ji,Jv,fun u w=>?_⟩
  rw [Ju,Ju]
  change B (A (0,u)) (A (0,w))=inner ℝ u w
  rw [GR]
  have aux (x : ℝ×SpaceModel) : G (A x)=e x := G.apply_symm_apply _
  rw [aux,aux]
  have L := horizon_corner_flux_frame_split_flat_pair (0,u) (0,w)
  simpa [chronologyFlatForm,normWedgeSplitLorentzPair] using L

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_any_original_true_timelike_vertical_owns_a_native_spacelike_transverse_screen



