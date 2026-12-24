import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_SMOOTH_PARTITION_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_MOLLIFIER_UNIFORM_HOLDER_R2

/-! Honest smoothing of data on a filled chart: convolution stays
inside the reserved chart plateau, and its compactly supported
lift is smooth on the original filling including outside the chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff Manifold
noncomputable section

theorem actualFilling_mollification_support_le
    (f : SpaceModel→ℝ) (z : SpaceModel) (r S : ℝ)
    (k : ContDiffBump (0:SpaceModel)) (kr : k.rOut≤S)
    (fs : tsupport f⊆closedBall z r) :
    tsupport (realMollification volume (k.normed volume) f)⊆closedBall z (r+S) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra H
  apply hx
  rw [realMollification_read]
  have Z (y : SpaceModel) : k.normed volume (x-y)*f y=0 := by
    by_cases p : f y=0
    · rw [p,mul_zero]
    · have Y := mem_closedBall.mp (fs (subset_tsupport f p))
      by_cases q : k.normed volume (x-y)=0
      · rw [q,zero_mul]
      · have K := subset_tsupport (k.normed (volume : Measure SpaceModel)) q
        rw [k.tsupport_normed_eq,mem_closedBall,dist_zero_right,←dist_eq_norm] at K
        exact (H (mem_closedBall.mpr ((dist_triangle x y z).trans
          ((add_le_add (K.trans kr) Y).trans_eq (add_comm _ _))))).elim
  simp only [Z,integral_zero]

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]

def actualFillingZeroLift (e : OpenPartialHomeomorph B SpaceModel) (q : SpaceModel→ℝ) : B→ℝ := by
  classical
  exact e.source.piecewise (q∘e) (fun _=>0)

theorem actualFilling_chart_smooth_zero_lift
    (e : OpenPartialHomeomorph B SpaceModel)
    (E : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ e e.source)
    (q : SpaceModel→ℝ) (Q : ContDiff ℝ ∞ q) (qc : HasCompactSupport q)
    (qs : tsupport q⊆e.target) :
    ContMDiff CutModel 𝓘(ℝ) ∞ (actualFillingZeroLift e q) ∧
      tsupport (actualFillingZeroLift e q)⊆e.symm '' tsupport q ∧
      EqOn (actualFillingZeroLift e q) (q∘e) e.source := by
  let K := e.symm '' tsupport q
  have Kc : IsCompact K := qc.image_of_continuousOn (e.continuousOn_symm.mono qs)
  have Ko : IsClosed K := Kc.isClosed
  have kS : K⊆e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (qs hy)
  have eq : EqOn (actualFillingZeroLift e q) (q∘e) e.source := by
    intro x hx
    simp [actualFillingZeroLift,Set.piecewise,hx]
  have zz (x : B) (hx : x∉K) : actualFillingZeroLift e q x=0 := by
    by_cases h : x∈e.source
    · rw [eq h]
      change q (e x)=0
      exact image_eq_zero_of_notMem_tsupport (fun eY=>hx ⟨e x,eY,e.left_inv h⟩)
    · simp [actualFillingZeroLift,Set.piecewise,h]
  refine ⟨?_,closure_minimal (fun x h=>by by_contra! H; exact h (zz x H)) Ko,eq⟩
  intro x
  by_cases h : x∈e.source
  · have H := ((contMDiff_iff_contDiff.mpr Q).comp_contMDiffOn E).congr eq
    exact H.contMDiffAt (e.open_source.mem_nhds h)
  · have j : actualFillingZeroLift e q=ᶠ[𝓝 x] fun _=>0 :=
      (Ko.isOpen_compl.eventually_mem (fun k=>h (kS k))).mono zz
    exact contMDiffAt_const.congr_of_eventuallyEq j

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_mollification_support_le
#print axioms EMClassification.Tod4.actualFilling_chart_smooth_zero_lift
