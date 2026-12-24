import TOD6_OTHER_END_ACTUAL_ORDINARY_SAME_MARKED_CUT_SIGNED_GERM_R3
import TOD6_OTHER_END_ACTUAL_ORDINARY_OWN_SIGNED_NULL_METRIC_R3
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
theorem OriginalKIDEndContext.other_end_actual_ordinary_cut_sign_same_normalized_conormal
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
        l.point = Q.selectedEnd.ι x →
        ((l.point ∈ Q.raw.HplusClosed ∧ l.point ∉ Q.raw.HminusClosed) ∨
         (l.point ∈ Q.raw.HminusClosed ∧ l.point ∉ Q.raw.HplusClosed)) →
        ∃ F : SpaceModel → ℝ, ∃ v : SpaceModel, ∃ c : ℝ,
          F x = 0 ∧ ContDiffAt ℝ ∞ F x ∧ c ≠ 0 ∧ endMatrixPair (Q.endMetric x) v v = 1 ∧
          (∀ u, fderiv ℝ F x u = c * endMatrixPair (Q.endMetric x) v u) ∧
          (∀ᶠ y in 𝓝 x, Q.selectedEnd.ι y ∈ Q.raw.outside ↔ 0 < F y) := by
  obtain ⟨R,hR,hN⟩ := Q.other_end_actual_native_signed_null_normalizes_on_same_marked_cut
  refine ⟨R,Q.beyond_original_radius.le.trans hR,?_⟩
  intro x hx l hE hSide
  let p := Q.selectedEnd.ι x
  let z := extChartAt STModel p p
  let G := coordTensor Q.raw.g p
  have hFar := Q.beyond_original_radius.trans (hR.trans_lt hx)
  obtain ⟨hFuture,hPast⟩ := Q.raw.other_end_actual_ordinary_label_has_original_visibility l
  have hAmbient : ∃ f : SpaceTimeModel → ℝ, ∃ k : SpaceTimeModel,
      f z = 0 ∧ ContDiffAt ℝ ∞ f z ∧ k ≠ 0 ∧ chartB G z k k = 0 ∧
      (∀ u, fderiv ℝ f z u = -chartB G z u k) ∧
      (∀ᶠ q in 𝓝 p, q ∈ Q.raw.outside ↔ 0 < f (extChartAt STModel p q)) := by
    rcases hSide with ⟨hP,hnM⟩ | ⟨hM,hnP⟩
    · have hP' : p ∈ Q.raw.HplusClosed := Eq.mp (congrArg (fun q : M => q ∈ Q.raw.HplusClosed) hE) hP
      have hv' : p ∈ chronoFuture Q.raw.g Q.raw.timeDirection Q.raw.saturatedEnd :=
        Eq.mp (congrArg (fun q : M => q ∈ chronoFuture Q.raw.g Q.raw.timeDirection Q.raw.saturatedEnd) hE)
          (hFuture hnM)
      obtain ⟨V,_,_,D,hD⟩ := Q.raw.original_future_horizon_smooth_physical_rigidity hP' hv'
      exact D.ordinary_own_signed_boundary_has_same_nonzero_null hD
    · have hM' : p ∈ Q.raw.HminusClosed := Eq.mp (congrArg (fun q : M => q ∈ Q.raw.HminusClosed) hE) hM
      have hv' : p ∈ chronoPast Q.raw.g Q.raw.timeDirection Q.raw.saturatedEnd :=
        Eq.mp (congrArg (fun q : M => q ∈ chronoPast Q.raw.g Q.raw.timeDirection Q.raw.saturatedEnd) hE)
          (hPast hnP)
      obtain ⟨V,_,_,D,hD⟩ := Q.raw.original_past_horizon_smooth_physical_rigidity hM' hv'
      obtain ⟨f,k,hf,hC,hne,hNull,hd,hs⟩ := D.ordinary_own_signed_boundary_has_same_nonzero_null hD
      have he := Q.raw.horizonTimeReverse_outside
      exact ⟨f,k,hf,hC,hne,hNull,hd,he ▸ hs⟩
  obtain ⟨f,k,hf,hfC,hne,hNull,hd,hs⟩ := hAmbient
  obtain ⟨h0,hFc,_,hS⟩ := Q.raw.actual_original_marked_cut_pulls_single_signed_constraint
    Q.selectedEnd x hFar Q.raw.outside f hf hfC hs
  have hD' (u : SpaceTimeModel) : fderiv ℝ f z u = (-1) * chartB G z k u := by
    rw [hd,chartB_symm Q.raw.g Q.raw.lorentz p z u k,neg_one_mul]
  obtain ⟨v,hv,hn,_,hV⟩ := hN x hx f k (-1)
    (hfC.differentiableAt (by simp)) hne hNull (by norm_num) hD'
  refine ⟨f ∘ Q.endMap p,v,(-1)*(-chartB G z (Q.normOriginalEndNormalWritten p x) k),
    h0,hFc,?_,hv,hV,hS⟩
  exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr hn)

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_ordinary_cut_sign_same_normalized_conormal
