import TOD4_TOD5_GRAPH_ACTUAL_THE_UNCHANGED_TWO_INTERIORS_AND_THEIR_TRUE_TERMINAL_HALF_COLLARS_BUILD_ONE_CLOSED_SMOOTH_FILLING_ATLAS
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open scoped Topology ContDiff Manifold
noncomputable section

variable {B E I J : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : B→ℝ}

def c30rTod5ReflectedDoubleChartIndex : ActualFillingWrittenDoubleIndex I J→ActualFillingWrittenDoubleIndex I J
  | .inl (s,i) => .inl (!s,i)
  | .inr j => .inr j

/-- The original same-coordinate copies use the identity column;
the terminal chart uses the actual signed radial reflection. -/
def c30rTod5DoubleReflectionWrittenColumn :
    ActualFillingWrittenDoubleIndex I J→(ℝ×E)→L[ℝ](ℝ×E)
  | .inl _ => ContinuousLinearMap.id ℝ (ℝ×E)
  | .inr _ => (-ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

theorem ActualFillingOriginalInteriorAndTerminalCharts.original_reflection_reads_its_own_exact_chart_column
    (C : ActualFillingOriginalInteriorAndTerminalCharts d I J E)
    (i : ActualFillingWrittenDoubleIndex I J)
    (p : ActualFillingDouble d) (pI : p∈(C.writtenDoubleChart i).source) :
    let j := c30rTod5ReflectedDoubleChartIndex i
    let A : (ℝ×E)→L[ℝ](ℝ×E) := c30rTod5DoubleReflectionWrittenColumn i
    actualFillingDoubleReflect d p∈(C.writtenDoubleChart j).source ∧
    C.writtenDoubleChart j (actualFillingDoubleReflect d p)=A (C.writtenDoubleChart i p) := by
  rcases i with ⟨s,i⟩|j
  · change p.val.2∈(C.core i).source ∧ actualFillingDoubleOpenSide d s p at pI
    change ((actualFillingDoubleReflect d p).val.2∈(C.core i).source ∧
      actualFillingDoubleOpenSide d (!s) (actualFillingDoubleReflect d p)) ∧
      C.core i (actualFillingDoubleReflect d p).val.2=C.core i p.val.2
    refine ⟨⟨pI.1,?_⟩,rfl⟩
    cases s
    · exact neg_pos.mpr (show p.val.1<0 from pI.2)
    · exact neg_lt_zero.mpr (show 0<p.val.1 from pI.2)
  · change p.val.2∈(C.terminal j).source at pI
    refine ⟨pI,?_⟩
    exact C.originalChartReadsSameCopyAndExactJoin.2 j p

/-- On the actual closed signed filling, exchange of the two copies
is a smooth involution. In the exact corresponding physical charts
both its map and derivative are unchanged on a full original copy
and reverse only the radial column in a signed terminal room. -/
theorem ActualFillingOriginalInteriorAndTerminalCharts.original_reflection_is_smooth_and_has_its_actual_signed_derivative
    (C : ActualFillingOriginalInteriorAndTerminalCharts d I J E) :
    let X := ActualFillingDouble d
    let _ : ChartedSpace (ℝ×E) X := C.closedWrittenDoubleCover.sameChartedSpace d
    let m := modelWithCornersSelf ℝ (ℝ×E)
    let R := actualFillingDoubleReflect d
    ContMDiff m m ∞ R ∧ Involutive R ∧
      ∀ (i : ActualFillingWrittenDoubleIndex I J) (p : X),p∈(C.writtenDoubleChart i).source→
        let e := C.writtenDoubleChart i
        let f := C.writtenDoubleChart (c30rTod5ReflectedDoubleChartIndex i)
        let A : (ℝ×E)→L[ℝ](ℝ×E) := c30rTod5DoubleReflectionWrittenColumn i
        (fun y=>f (R (e.symm y)))=ᶠ[𝓝 (e p)] A ∧
        fderiv ℝ (fun y=>f (R (e.symm y))) (e p)=A := by
  intro X xChart m R
  letI : ChartedSpace (ℝ×E) X := xChart
  letI : IsManifold m ∞ X := C.closedWrittenDoubleCover.sameDoubleIsManifold d
  let a := C.writtenDoubleChart
  have maxAtlas (i : ActualFillingWrittenDoubleIndex I J) : a i∈IsManifold.maximalAtlas m ∞ X :=
    IsManifold.subset_maximalAtlas (I:=m) (n:=∞)
      (show a i∈range C.closedWrittenDoubleCover.chart from ⟨i,rfl⟩)
  have reads (i : ActualFillingWrittenDoubleIndex I J) (p : X) (P : p∈(a i).source) :
      let f := a (c30rTod5ReflectedDoubleChartIndex i)
      let A : (ℝ×E)→L[ℝ](ℝ×E) := c30rTod5DoubleReflectionWrittenColumn i
      R p∈f.source ∧ f (R p)=A (a i p) :=
    C.original_reflection_reads_its_own_exact_chart_column i p P
  refine ⟨?_,(actualFillingDouble_reflection_is_continuous_involution d).2,?_⟩
  · intro p
    obtain ⟨i,P⟩ := C.closedWrittenDoubleCover.cover p
    let j := c30rTod5ReflectedDoubleChartIndex i
    let A : (ℝ×E)→L[ℝ](ℝ×E) := c30rTod5DoubleReflectionWrittenColumn i
    have u : ContMDiffAt m m ∞ (a i) p := contMDiffAt_of_mem_maximalAtlas (maxAtlas i) P
    have v : ContMDiffAt m m ∞ (a j).symm (A (a i p)) := by
      rw [←(reads i p P).2]
      exact contMDiffAt_symm_of_mem_maximalAtlas (maxAtlas j) ((a j).map_source (reads i p P).1)
    have c : ContMDiff m m ∞ A := contMDiff_iff_contDiff.mpr A.contDiff
    have h := v.comp p (c.contMDiffAt.comp p u)
    apply h.congr_of_eventuallyEq
    filter_upwards [(a i).open_source.mem_nhds P] with q Q
    change R q=(a j).symm (A (a i q))
    rw [←(reads i q Q).2,(a j).left_inv (reads i q Q).1]
  · intro i p P e f A
    have h : (fun y=>f (R (e.symm y)))=ᶠ[𝓝 (e p)] A := by
      filter_upwards [e.open_target.mem_nhds (e.map_source P)] with y Y
      exact (reads i (e.symm y) (e.map_target Y)).2.trans (congrArg A (e.right_inv Y))
    exact ⟨h,h.fderiv_eq.trans A.fderiv⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingOriginalInteriorAndTerminalCharts.original_reflection_is_smooth_and_has_its_actual_signed_derivative
