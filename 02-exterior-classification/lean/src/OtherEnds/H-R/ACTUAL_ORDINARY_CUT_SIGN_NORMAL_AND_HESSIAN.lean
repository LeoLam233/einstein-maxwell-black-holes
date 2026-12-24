import TOD6_OTHER_END_ACTUAL_ORDINARY_SAME_MARKED_CUT_SIGNED_GERM_R3
import TOD6_OTHER_END_ACTUAL_ORDINARY_OWN_SIGNED_NULL_METRIC_R3_EXACT
import TOD6_OTHER_END_ACTUAL_ORDINARY_OWN_SIGNED_HESSIAN_PHYSICAL_R3
import TOD6_OTHER_END_ACTUAL_SAME_NATIVE_SIGNED_HESSIAN_FROM_TG_R3
import TOD6_OTHER_END_ACTUAL_NATIVE_SIGNED_NULL_NORMALIZES_SAME_MARKED_CUT_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

/-- At either original ordinary end label, the real signed scalar has a
nonzero covector on the spatial marked initial cut. The generator, sign,
and unit spatial normalization all come from the same original graph. -/
theorem OriginalKIDEndContext.other_end_actual_ordinary_cut_same_sign_normal_and_hessian
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
        l.point = Q.selectedEnd.ι x →
        ((l.point ∈ Q.raw.HplusClosed ∧ l.point ∉ Q.raw.HminusClosed) ∨
         (l.point ∈ Q.raw.HminusClosed ∧ l.point ∉ Q.raw.HplusClosed)) →
        ∃ F : SpaceModel → ℝ, ∃ v : SpaceModel, ∃ c n : ℝ,
          F x = 0 ∧ ContDiffAt ℝ ∞ F x ∧ c ≠ 0 ∧ |n| = |c| ∧ endMatrixPair (Q.endMetric x) v v = 1 ∧
          (∀ u, fderiv ℝ F x u = c * endMatrixPair (Q.endMetric x) v u) ∧
          (∀ᶠ y in 𝓝 x, Q.selectedEnd.ι y ∈ Q.raw.outside ↔ 0 < F y) ∧
          (∀ w u, fderiv ℝ F x w = 0 → fderiv ℝ F x u = 0 →
            fderiv ℝ (fderiv ℝ F) x w u -
              fderiv ℝ F x (normCutIntrinsicGamma Q.endMetric x w u) = endMatrixPair (Q.endSecond x) w u * n) := by
  obtain ⟨R,hR,hN⟩ := Q.other_end_actual_native_signed_null_normalizes_on_same_marked_cut
  obtain ⟨R₁,_,hGauss⟩ := Q.other_end_actual_same_native_signed_hessian_from_TG
  refine ⟨max R R₁,(Q.beyond_original_radius.le.trans hR).trans (le_max_left _ _),?_⟩
  intro x hx' l hE hSide
  have hx : R < ‖x‖ := (le_max_left _ _).trans_lt hx'
  have hx₁ : R₁ < ‖x‖ := (le_max_right _ _).trans_lt hx'
  let p := Q.selectedEnd.ι x
  let z := extChartAt STModel p p
  let G := coordTensor Q.raw.g p
  have hFar := Q.beyond_original_radius.trans (hR.trans_lt hx)
  obtain ⟨hFuture,hPast⟩ := Q.raw.other_end_actual_ordinary_label_has_original_visibility l
  have hAmbient : ∃ f : SpaceTimeModel → ℝ, ∃ k : SpaceTimeModel,
      f z = 0 ∧ ContDiffAt ℝ ∞ f z ∧ k ≠ 0 ∧ chartB G z k k = 0 ∧
      (∀ u, fderiv ℝ f z u = -chartB G z u k) ∧
      (∀ᶠ q in 𝓝 p, q ∈ Q.raw.outside ↔ 0 < f (extChartAt STModel p q)) ∧
      (∀ a b, fderiv ℝ f z a = 0 → fderiv ℝ f z b = 0 →
        fderiv ℝ (fderiv ℝ f) z a b = fderiv ℝ f z (chartGamma G z a b)) := by
    rcases hSide with ⟨hP,hnM⟩ | ⟨hM,hnP⟩
    · have hP' : p ∈ Q.raw.HplusClosed := Eq.mp (congrArg (fun q : M => q ∈ Q.raw.HplusClosed) hE) hP
      have hv' : p ∈ chronoFuture Q.raw.g Q.raw.timeDirection Q.raw.saturatedEnd :=
        Eq.mp (congrArg (fun q : M => q ∈ chronoFuture Q.raw.g Q.raw.timeDirection Q.raw.saturatedEnd) hE)
          (hFuture hnM)
      obtain ⟨V,_,_,D,hD⟩ := Q.raw.original_future_horizon_smooth_physical_rigidity hP' hv'
      obtain ⟨f,k,hEq,hf,hC,hne,hNull,hCo,hd,hs⟩ := D.ordinary_own_signed_boundary_exact_height_and_same_nonzero_null hD
      refine ⟨f,k,hf,hC,hne,hNull,hd,hs,?_⟩
      intro a b ha hb
      have hKer (u : SpaceTimeModel) (hu : fderiv ℝ f z u = 0) :
          originalCornerAmbientConormal ((fluxBoxFrame 1 (by norm_num)).trans D.L)
            (fderiv ℝ D.b 0) u = 0 := by
        rw [hCo] at hu
        exact neg_eq_zero.mp hu
      rw [funext hEq]
      exact D.other_end_actual_own_signed_hessian_on_ordinary_sheet hD a b (hKer a ha) (hKer b hb)
    · have hM' : p ∈ Q.raw.HminusClosed := Eq.mp (congrArg (fun q : M => q ∈ Q.raw.HminusClosed) hE) hM
      have hv' : p ∈ chronoPast Q.raw.g Q.raw.timeDirection Q.raw.saturatedEnd :=
        Eq.mp (congrArg (fun q : M => q ∈ chronoPast Q.raw.g Q.raw.timeDirection Q.raw.saturatedEnd) hE)
          (hPast hnP)
      obtain ⟨V,_,_,D,hD⟩ := Q.raw.original_past_horizon_smooth_physical_rigidity hM' hv'
      obtain ⟨f,k,hEq,hf,hC,hne,hNull,hCo,hd,hs⟩ := D.ordinary_own_signed_boundary_exact_height_and_same_nonzero_null hD
      have he := Q.raw.horizonTimeReverse_outside
      refine ⟨f,k,hf,hC,hne,hNull,hd,he ▸ hs,?_⟩
      intro a b ha hb
      have hKer (u : SpaceTimeModel) (hu : fderiv ℝ f z u = 0) :
          originalCornerAmbientConormal ((fluxBoxFrame 1 (by norm_num)).trans D.L)
            (fderiv ℝ D.b 0) u = 0 := by
        rw [hCo] at hu
        exact neg_eq_zero.mp hu
      rw [funext hEq]
      exact D.other_end_actual_own_signed_hessian_on_ordinary_sheet hD a b (hKer a ha) (hKer b hb)
  obtain ⟨f,k,hf,hfC,hne,hNull,hd,hs,hTG⟩ := hAmbient
  obtain ⟨h0,hFc,hChain,hS⟩ := Q.raw.actual_original_marked_cut_pulls_single_signed_constraint
    Q.selectedEnd x hFar Q.raw.outside f hf hfC hs
  have hD' (u : SpaceTimeModel) : fderiv ℝ f z u = (-1) * chartB G z k u := by
    rw [hd,chartB_symm Q.raw.g Q.raw.lorentz p z u k,neg_one_mul]
  obtain ⟨v,hv,hn,_,hV⟩ := hN x hx f k (-1)
    (hfC.differentiableAt (by simp)) hne hNull (by norm_num) hD'
  let j := Q.endMap p
  let N := Q.normOriginalEndNormalWritten p x
  let c := (-1)*(-chartB G z N k)
  let d := fderiv ℝ f z N
  have hC : c ≠ 0 := mul_ne_zero (by norm_num) (neg_ne_zero.mpr hn)
  have hAbs : |d| = |c| := by
    change |fderiv ℝ f z N| = |(-1)*(-chartB G z N k)|
    rw [hd]
    simp
  refine ⟨f ∘ j,v,c,d,h0,hFc,hC,hAbs,hv,hV,hS,?_⟩
  intro w u hw hu
  have hJ : fderiv ℝ (f ∘ j) x = (fderiv ℝ f z).comp (fderiv ℝ j x) := hChain
  have hKer (a : SpaceModel) (ha : fderiv ℝ (f ∘ j) x a = 0) :
      fderiv ℝ f z (fderiv ℝ j x a) = 0 :=
    (congrArg (fun L : SpaceModel →L[ℝ] ℝ => L a) hJ).symm.trans ha
  exact hGauss x hx₁ f w u (hfC.of_le (by simp))
    (hTG (fderiv ℝ j x w) (fderiv ℝ j x u) (hKer w hw) (hKer u hu))

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_ordinary_cut_same_sign_normal_and_hessian