import integration_tod3.RestActualOriginalHarmonicKomarLens
import DOC_ACTUAL_TAIL_COORDINATE_INVERSE_R4
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Smooth recovery of the *same* original tail label from a physical
manifold chart. No new branch of the inverse is chosen: the given
continuous physical reader agrees with the actual local inverse by
its graph. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem rest_mass_actual_continuous_true_local_inverse_germ
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E→E) (u g : X→E) (x : X) (L : E ≃L[ℝ] E)
    (cf : ContDiffAt ℝ ∞ f (u x)) (df : HasFDerivAt f L.toContinuousLinearMap (u x))
    (uC : ContinuousAt u x) (gC : ContDiffAt ℝ ∞ g x) (read : f ∘ u=ᶠ[𝓝 x]g) :
    ContDiffAt ℝ ∞ u x := by
  let K := cf.toOpenPartialHomeomorph f df (by simp)
  have src : u x∈K.source := cf.mem_toOpenPartialHomeomorph_source df (by simp)
  have near : ∀ᶠ y in 𝓝 x,u y∈K.source := uC.eventually (K.open_source.eventually_mem src)
  have E : u=ᶠ[𝓝 x](K.symm ∘ g) := by
    filter_upwards [near,read] with y hy ry
    have Q : K (u y)=g y := ry
    exact (K.left_inv hy).symm.trans (congrArg K.symm Q)
  have smooth : ContDiffAt ℝ ∞ K.symm (g x) := by
    rw [←read.eq_of_nhds]
    exact cf.to_localInverse df (by simp)
  exact (smooth.comp x gC).congr_of_eventuallyEq E

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_raw_tail_true_linear_equivalence
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : SpaceTimeModel)
    (far : H.R<‖(normOriginalTailFrame.symm z).2‖)
    (floor : H.TailFloor (normOriginalTailFrame.symm z).2)
    (src : H.normTailPhysicalPoint z∈(extChartAt STModel p).source) :
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
      HasFDerivAt (H.normRealTailChart p) L.toContinuousLinearMap z := by
  let a := normOriginalTailFrame.symm z
  let J := normOriginalTailFrame.symm
  have d : DifferentiableAt ℝ (H.tailWrite p) (a.1,a.2) := H.tailWrite_diff p far src
  obtain ⟨K,KL⟩ := H.tailWrite_leftInverse p far floor src
  have F : HasFDerivAt (H.normRealTailChart p)
      ((fderiv ℝ (H.tailWrite p) a).comp J.toContinuousLinearMap) z :=
    d.hasFDerivAt.comp z J.toContinuousLinearMap.hasFDerivAt
  let D := (fderiv ℝ (H.tailWrite p) a).comp J.toContinuousLinearMap
  have I : Injective D.toLinearMap := by
    intro x y h
    exact J.injective (KL.injective h)
  have Q : Surjective D.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) rfl).mp I
  let L := (LinearEquiv.ofBijective D.toLinearMap ⟨I,Q⟩).toContinuousLinearEquiv
  have eq : L.toContinuousLinearMap=D := by ext x i; rfl
  exact ⟨L,eq.symm ▸ F⟩

theorem rest_mass_actual_original_raw_tail_read_smooth_in_same_physical_chart
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (r : SpaceModel→SpaceTimeModel) (P : SpaceModel→M) (x : SpaceModel)
    (far : H.R<‖(normOriginalTailFrame.symm (r x)).2‖)
    (floor : H.TailFloor (normOriginalTailFrame.symm (r x)).2)
    (src : H.normTailPhysicalPoint (r x)∈(extChartAt STModel p).source)
    (rC : ContinuousAt r x)
    (PC : ContDiffAt ℝ ∞ (extChartAt STModel p ∘ P) x)
    (eq : H.normTailPhysicalPoint ∘ r=ᶠ[𝓝 x]P) :
    ContDiffAt ℝ ∞ r x := by
  obtain ⟨L,Ld⟩ := rest_mass_actual_raw_tail_true_linear_equivalence H p (r x) far floor src
  have RE : H.normRealTailChart p ∘ r=ᶠ[𝓝 x](extChartAt STModel p ∘ P) :=
    eq.mono (fun y hy=>congrArg (extChartAt STModel p) hy)
  exact rest_mass_actual_continuous_true_local_inverse_germ _ _ _ x L
    (H.norm_real_tailChart_CTop p (r x) far src) Ld rC PC RE

#print axioms rest_mass_actual_continuous_true_local_inverse_germ
#print axioms rest_mass_actual_raw_tail_true_linear_equivalence
#print axioms rest_mass_actual_original_raw_tail_read_smooth_in_same_physical_chart
end
end EMClassification.Tod3.RestHarmonic
