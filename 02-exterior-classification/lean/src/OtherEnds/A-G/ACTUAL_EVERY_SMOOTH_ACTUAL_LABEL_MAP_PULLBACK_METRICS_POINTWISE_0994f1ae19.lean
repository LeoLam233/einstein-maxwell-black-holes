import TOD2_FORWARD_ACTUAL_OPEN_CHART_BOTH_DERIVATIVES_ARE_MUTUAL_INVERSES_M1
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.a_label_transition_that_intertwines_two_actual_physical_sections_and_the_original_stationary_motion_preserves_their_true_pulled_back_physical_bilinear_metrics
    {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H:ClassificationInput (M:=M) (S:=S)) (A:E→M) (B:F→M) (P:E→F) (s:ℝ) (x:E)
    (ad:MDifferentiableAt 𝓘(ℝ,E) STModel A x) (bd:MDifferentiableAt 𝓘(ℝ,F) STModel B (P x))
    (pd:DifferentiableAt ℝ P x) (eq:B ∘ P=ᶠ[𝓝 x] H.flow.eval s ∘ A):
    ∀u v:E,H.g (B (P x)) (mfderiv 𝓘(ℝ,F) STModel B (P x) (fderiv ℝ P x u)) (mfderiv 𝓘(ℝ,F) STModel B (P x) (fderiv ℝ P x v))=
      H.g (A x) (mfderiv 𝓘(ℝ,E) STModel A x u) (mfderiv 𝓘(ℝ,E) STModel A x v):=by
  let I:=𝓘(ℝ,E)
  let J:=𝓘(ℝ,F)
  let T:=mfderiv I STModel A x
  let Z:=mfderiv STModel STModel (H.flow.eval s) (A x)
  let V:=fun b:E=>mfderiv J STModel B (P x) (fderiv ℝ P x b)
  have ep:B (P x)=H.flow.eval s (A x):=eq.self_of_nhds
  have Mdot:MDifferentiableAt I J P x:=mdifferentiableAt_iff_differentiableAt.mpr pd
  have Sdot:MDifferentiableAt STModel STModel (H.flow.eval s) (A x):=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
  have jet(u:E):V u=Z (T u):=by
    have left:=mfderiv_comp_apply x bd Mdot u
    rw [mfderiv_eq_fderiv] at left
    have right:=mfderiv_comp_apply x Sdot ad u
    have equiv:=eq.mfderiv_eq (I:=I) (I':=STModel)
    exact left.symm.trans ((DFunLike.congr_fun equiv u).trans right)
  intro u v
  change H.g (B (P x)) (V u) (V v)=H.g (A x) (T u) (T v)
  rw [ep,jet u,jet v]
  exact ((H.metric_stationary s).2 (A x) (T u) (T v)).symm
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_label_transition_that_intertwines_two_actual_physical_sections_and_the_original_stationary_motion_preserves_their_true_pulled_back_physical_bilinear_metrics
