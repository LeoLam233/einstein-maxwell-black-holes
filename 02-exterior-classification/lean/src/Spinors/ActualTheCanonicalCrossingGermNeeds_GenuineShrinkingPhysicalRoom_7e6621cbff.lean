import integration_tod3.SpinActualTheSameInwardSwitchGermsSupplyBothRegistrationsOfTheCanonicalCompactFaceTraces
import integration_tod3.SpinActualRestrictedPhysicalLift

/-! A genuine inward representative exists in one actual crossing
room, not on the entire overlap of two atlas charts. That local
agreement is all the true four branch germs need. The neighborhood
is obtained from the real transition of the same physical atlas. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7900000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actual_original_one_canonical_crossing_germ_from_agreement_only_in_its_own_physical_open_room
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (W : ActualWrittenSwitchedField (A.restrictOpen U Uo))
    (d : M→ℝ) (j : M→SpaceModel) (p x : M) (xU : x∈U) (xp : x∈(A.chart p).source)
    (V : Set SpaceModel) (Vo : IsOpen V) (xV : A.chart p x∈V)
    (a b : SpaceModel→ℝ) (E J : SpaceModel→Tangent) :
    let C := A.restrictOpen U Uo
    let X : U := ⟨x,xU⟩
    let F := A.transition x p
    (d x=W.readIntrinsic X) →
    ((fun i=>j x i)=actualNativeSwitchVector (W.left X) (W.right X) (W.E X) (W.J X) (C.chart X X)) →
    (∀ y∈(C.chart X).target,(A.chart x).symm y∈(A.chart p).source→F y∈V→
      a (F y)=W.left X y ∧ b (F y)=W.right X y ∧
      actualNativeSpatialVectorPull F E y=W.E X y ∧ actualNativeSpatialVectorPull F J y=W.J X y) →
    ActualOriginalInwardPointSwitchGerm A p x d j a b E J := by
  intro C X F d₀ j₀ read
  let y := A.chart x x
  have yC : C.chart X X=y := A.restrictOpenChart_apply U Uo X X
  have hy : y∈(C.chart X).target := yC ▸ (C.chart X).map_source (C.memSource X)
  have ft : F y=A.chart p x := A.transition_reads (A.memSource x)
  have fd : DifferentiableAt ℝ F y := A.transitionDiff x p x ⟨A.memSource x,xp⟩
  have fy : F y∈V := by rw [ft];exact xV
  have v : ∀ᶠ z in 𝓝 y,F z∈V :=
    fd.continuousAt (Vo.eventually_mem fy)
  have G := actual_spatialAtlas_local_written_overlap A x p x ⟨A.memSource x,xp⟩
  have all : ∀ᶠ z in 𝓝 y,a (F z)=W.left X z ∧ b (F z)=W.right X z ∧
      actualNativeSpatialVectorPull F E z=W.E X z ∧ actualNativeSpatialVectorPull F J z=W.J X z := by
    filter_upwards [(C.chart X).open_target.eventually_mem hy,G,v] with z hz overlap hv
    exact read z hz overlap.2.2 hv
  have ud (L : SpaceModel→ℝ) (Ls : ContDiffOn ℝ ∞ L (C.chart X).target) : DifferentiableAt ℝ L y :=
    ((Ls y hy).contDiffAt ((C.chart X).open_target.mem_nhds hy)).differentiableAt (by simp)
  refine ⟨W.left X, W.right X, W.E X, W.J X,
    (fun i=>ud _ (W.smoothE X i)), (fun i=>ud _ (W.smoothJ X i)),
    all.mono (fun _ k=>k.1), all.mono (fun _ k=>k.2.1),
    all.mono (fun _ k=>k.2.2.1), all.mono (fun _ k=>k.2.2.2), ?_, ?_⟩
  · rw [d₀]
    change actualNativeSwitchIntrinsicDensity (C.metric X) (W.left X) (W.right X) (W.E X) (W.J X) (C.chart X X)=
      actualNativeSwitchIntrinsicDensity (A.metric x) (W.left X) (W.right X) (W.E X) (W.J X) y
    rw [yC]
    rfl
  · simpa only [yC] using j₀

#print axioms actual_original_one_canonical_crossing_germ_from_agreement_only_in_its_own_physical_open_room
end
end EMClassification.Tod3.SwitchedFlux

