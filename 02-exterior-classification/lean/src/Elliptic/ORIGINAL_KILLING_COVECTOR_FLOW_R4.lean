import TOD4_EXTERIOR_ONE_NATURAL_R3
import TOD4_LOCAL_ACTUAL_ELECTRIC_R3
import STATIONARY_GENERATOR_PUSHFORWARD

/-! Same original stationary Killing one-form and exterior derivative:
the true stationary flow carries T to itself, preserves g, and the
second derivative of the actual flow chart cancels in d(T♭). -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology ContDiff BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem originalKillingCovector_stationary_written_point
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t : ℝ) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (hQ : H.flow.eval t ((extChartAt STModel p).symm x) ∈ (extChartAt STModel p).source) :
    let P : SpaceTimeModel → SpaceTimeModel := fun y => chartWrittenFlow H.flow p (t,y)
    let A := physicalOneCoord H.g H.T p
    pullChartOne P A x = A x := by
  let e := extChartAt STModel p
  let y := e.symm x
  let z := H.flow.eval t y
  let P : SpaceTimeModel → SpaceTimeModel := fun y => chartWrittenFlow H.flow p (t,y)
  let D := mfderiv STModel STModel (H.flow.eval t) y
  let E : SpaceTimeModel →L[ℝ] TVec y := mfderiv STModel STModel e.symm x
  have hφ : MDifferentiableAt STModel STModel (H.flow.eval t) y :=
    ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))
  have hT : D (H.T y) = H.T z :=
    stationaryGenerator_pushforward H.flow H.T H.complete_generator t y hφ
  have hq : H.flow.eval t y ∈ (chartAt SpaceTimeModel p).source := by
    simpa only [extChartAt_source] using hQ
  have hJac (u : SpaceTimeModel) :
      fderiv ℝ P x u = mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e z (D (E u)) := by
    have hh := writtenChart_actual_chain (H.flow.eval t) p p x u hx hφ hq
    change (mfderiv 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) P x u : SpaceTimeModel) = _ at hh
    rwa [mfderiv_eq_fderiv] at hh
  have hRead (u : SpaceTimeModel) :
      mfderiv STModel STModel e.symm (e z) (fderiv ℝ P x u) = D (E u) := by
    rw [hJac u]
    exact physicalTangent_chart_right_inverse_at_source p z hQ (D (E u))
  apply ContinuousLinearMap.ext
  intro u
  change H.g (e.symm (e z)) (H.T (e.symm (e z)))
      (mfderiv STModel STModel e.symm (e z) (fderiv ℝ P x u)) =
    H.g y (H.T y) (E u)
  rw [hRead u,e.left_inv hQ,← hT]
  exact ((H.metric_stationary t).2 y (H.T y) (E u)).symm

theorem originalKillingCovector_stationary_written_germ
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t : ℝ) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (hQ : H.flow.eval t ((extChartAt STModel p).symm x) ∈ (extChartAt STModel p).source) :
    let P : SpaceTimeModel → SpaceTimeModel := fun y => chartWrittenFlow H.flow p (t,y)
    let A := physicalOneCoord H.g H.T p
    pullChartOne P A =ᶠ[𝓝 x] A := by
  let e := extChartAt STModel p
  let W := e.target ∩ (H.flow.eval t ∘ e.symm) ⁻¹' e.source
  have hFE : ContinuousOn (H.flow.eval t ∘ e.symm) e.target :=
    ((H.metric_stationary t).1.continuous).comp_continuousOn (continuousOn_extChartAt_symm p)
  have hW : IsOpen W := hFE.isOpen_inter_preimage (isOpen_extChartAt_target p) (isOpen_extChartAt_source p)
  filter_upwards [hW.mem_nhds (show x ∈ W from ⟨hx,hQ⟩)] with y hy
  exact originalKillingCovector_stationary_written_point H p t y hy.1 hy.2

theorem originalKillingFlow_written_contDiffAt_two
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t : ℝ) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (hQ : H.flow.eval t ((extChartAt STModel p).symm x) ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ 2 (fun y => chartWrittenFlow H.flow p (t,y)) x := by
  let e := extChartAt STModel p
  have h1 : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) STModel 2 e.symm x :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hx)
  have h2 : ContMDiffAt STModel STModel 2 (H.flow.eval t) (e.symm x) :=
    ((H.metric_stationary t).1.of_le (by simp)).contMDiffAt
  have h3 : ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) 2 e (H.flow.eval t (e.symm x)) :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hQ)
  exact (h3.comp x (h2.comp x h1)).contDiffAt

theorem originalKillingTwo_stationary_written_axes
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t : ℝ) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (hQ : H.flow.eval t ((extChartAt STModel p).symm x) ∈ (extChartAt STModel p).source)
    (i j : Ix4) :
    let P : SpaceTimeModel → SpaceTimeModel := fun y => chartWrittenFlow H.flow p (t,y)
    let A := physicalOneCoord H.g H.T p
    exteriorOneAt A (P x) (fderiv ℝ P x (eAxis i)) (fderiv ℝ P x (eAxis j)) =
      exteriorOneAt A x (eAxis i) (eAxis j) := by
  let P : SpaceTimeModel → SpaceTimeModel := fun y => chartWrittenFlow H.flow p (t,y)
  let A := physicalOneCoord H.g H.T p
  have hP : ContDiffAt ℝ 2 P x := originalKillingFlow_written_contDiffAt_two H p t x hx hQ
  have hPout : P x ∈ (extChartAt STModel p).target :=
    (extChartAt STModel p).map_source hQ
  have hA : DifferentiableAt ℝ A (P x) :=
    actualPhysicalOneCoord_differentiable H H.g H.g_smooth p (P x) hPout
  have h := exteriorOneAt_pull P A x (eAxis i) (eAxis j) hP hA
  rw [exteriorOneAt_of_germ _ _ _ (originalKillingCovector_stationary_written_germ H p t x hx hQ)] at h
  exact h.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.originalKillingCovector_stationary_written_point
#print axioms EMClassification.Tod4.originalKillingTwo_stationary_written_axes