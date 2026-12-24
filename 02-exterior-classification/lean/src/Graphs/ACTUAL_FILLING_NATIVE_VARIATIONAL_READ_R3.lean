import TOD4_GRAPH_WEAK_COMPLETION_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CORE_WEAK_DERIVATIVE_R2

/-! Localization of the same measured energy by exact physical
probes. Only the smooth pairings are checked in coordinates;
they extend to the actual completed solution in its Hilbert norm,
without introducing independent local weak solutions. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology
noncomputable section
variable {L G : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem actualFilling_native_energy_probe_agreement_extends_to_completion
    (D : Submodule ℝ (StationaryGraphHilbertPair L G)) (A : G→L[ℝ]G)
    (t p : G)
    (H : ∀ w∈D, inner ℝ (A (stationaryGraphGradientRead w)) t=
      inner ℝ p (stationaryGraphGradientRead w))
    (u : StationaryGraphCompleted D) :
    inner ℝ (A (stationaryGraphCompleteGradient D u)) t=inner ℝ p (stationaryGraphCompleteGradient D u) := by
  let S := (innerSL ℝ t).comp (A.comp (stationaryGraphGradientRead (L:=L) (G:=G))) -
    (innerSL ℝ p).comp (stationaryGraphGradientRead (L:=L) (G:=G))
  have B (w : StationaryGraphHilbertPair L G) (hw : w∈D) : S w=0 := by
    change inner ℝ t (A (stationaryGraphGradientRead w))-
      inner ℝ p (stationaryGraphGradientRead w)=0
    rw [real_inner_comm (A (stationaryGraphGradientRead w)) t,H w hw,sub_self]
  have E := stationaryGraph_weakTest_closed D S B u
  change inner ℝ t (A (stationaryGraphCompleteGradient D u))-
    inner ℝ p (stationaryGraphCompleteGradient D u)=0 at E
  rw [real_inner_comm (A (stationaryGraphCompleteGradient D u)) t] at E
  exact sub_eq_zero.mp E

variable {B E F : Type*} [MeasurableSpace B] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompleteSpace F] in
theorem actualFilling_native_variational_output_same_local_weak_source
    (μ : Measure B) (ν : Measure E)
    (D : Submodule ℝ (StationaryGraphHilbertPair (StationaryGraphSpaceScalar μ)
      (StationaryGraphSpaceGradient μ F)))
    (A : StationaryGraphSpaceGradient μ F→L[ℝ]StationaryGraphSpaceGradient μ F)
    (u : StationaryGraphCompleted D) (f : StationaryGraphSpaceScalar μ) (O : Opens E)
    (source : E→ℝ) (flux : (E→ℝ)→E→ℝ)
    (test : {φ : E→ℝ//SmoothLocalTest O φ}→StationaryGraphCompleted D)
    (probe : {φ : E→ℝ//SmoothLocalTest O φ}→StationaryGraphSpaceGradient μ F)
    (H : ∀ φ w, w∈D→
      inner ℝ (A (stationaryGraphGradientRead w)) (stationaryGraphCompleteGradient D (test φ))=
        inner ℝ (probe φ) (stationaryGraphGradientRead w))
    (s : ∀ φ,(∫ x,inner ℝ (f x) (stationaryGraphCompleteScalar D (test φ) x) ∂μ)=
      ∫ y,φ.val y*source y ∂ν)
    (p : ∀ φ,(∫ x,inner ℝ (probe φ x) (stationaryGraphCompleteGradient D u x) ∂μ)=
      ∫ y,flux φ.val y ∂ν)
    (equation : ∀ v,inner ℝ (A (stationaryGraphCompleteGradient D u))
      (stationaryGraphCompleteGradient D v) = -inner ℝ f (stationaryGraphCompleteScalar D v)) :
    ∀ φ,SmoothLocalTest O φ→(∫ y,flux φ y ∂ν)= -(∫ y,φ y*source y ∂ν) := by
  intro φ Hφ
  let q : {φ : E→ℝ//SmoothLocalTest O φ} := ⟨φ,Hφ⟩
  have h := actualFilling_native_energy_probe_agreement_extends_to_completion
    D A (stationaryGraphCompleteGradient D (test q)) (probe q) (H q) u
  have r := equation (test q)
  rw [h,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,p q,s q] at r
  exact r

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_energy_probe_agreement_extends_to_completion
#print axioms EMClassification.Tod4.actualFilling_native_variational_output_same_local_weak_source
