import C30RTod5LiteralFillingReflectionInItsOwnPhysicalChartsR4
import C30RTod5NativeFillingChartCocycleR2

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix
open Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {B E I J : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : B→ℝ}

/-- This is the physical written reflection, including its actual
radial derivative. Repacking the spatial model conjugates the map;
it does not turn its radial sign into a choice of orientation. -/
def c30rTod5WrittenReflectionEquiv (i : ActualFillingWrittenDoubleIndex I J) :
    (ℝ×E)≃L[ℝ](ℝ×E) :=
  match i with
  | .inl _ => ContinuousLinearEquiv.refl ℝ (ℝ×E)
  | .inr _ =>
    { toLinearEquiv :=
        { toFun := fun y=>(-y.1,y.2)
          invFun := fun y=>(-y.1,y.2)
          left_inv := by rintro ⟨a,b⟩; simp
          right_inv := by rintro ⟨a,b⟩; simp
          map_add' := by rintro ⟨a,b⟩ ⟨x,y⟩; simp [neg_add,add_comm]
          map_smul' := by intro r y; simp [smul_neg] }
      continuous_toFun := continuous_fst.neg.prodMk continuous_snd
      continuous_invFun := continuous_fst.neg.prodMk continuous_snd }

theorem c30rTod5WrittenReflectionEquiv_apply
    (i : ActualFillingWrittenDoubleIndex I J) (v : ℝ×E) :
    c30rTod5WrittenReflectionEquiv i v=c30rTod5DoubleReflectionWrittenColumn i v := by
  cases i <;> rfl

structure C30RTod5NativeReflectionReads
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (η : ActualFillingDouble d→ActualFillingDouble d) where
  other : I→I
  frame : I→SpaceModel≃L[ℝ]SpaceModel
  reader : ∀ i x,x∈(C.chart i).source→
    η x∈(C.chart (other i)).source ∧ C.chart (other i) (η x)=frame i (C.chart i x)

/-- Every open signed room and the actual copy exchange keep the
same spatial physical coordinates except for the explicit signed
radial column on the terminal room. -/
def ActualFillingOriginalInteriorAndTerminalCharts.repackedNativeReflection
    (D : ActualFillingOriginalInteriorAndTerminalCharts d I J E) (P : (ℝ×E)≃L[ℝ]SpaceModel) :
    C30RTod5NativeReflectionReads (D.closedWrittenDoubleCover.repackNative P)
      (actualFillingDoubleReflect d) where
  other := c30rTod5ReflectedDoubleChartIndex
  frame i := P.symm.trans ((c30rTod5WrittenReflectionEquiv i).trans P)
  reader i x X := by
    have U : x∈(D.writtenDoubleChart i).source := by
      change x∈(D.closedWrittenDoubleCover.repackNativeChart P i).source at X
      rw [D.closedWrittenDoubleCover.repackNativeChart_source P i] at X
      exact X
    have q := D.original_reflection_reads_its_own_exact_chart_column i x U
    refine ⟨?_,?_⟩
    · change actualFillingDoubleReflect d x∈
        (D.closedWrittenDoubleCover.repackNativeChart P (c30rTod5ReflectedDoubleChartIndex i)).source
      rw [D.closedWrittenDoubleCover.repackNativeChart_source]
      exact q.1
    · change P (D.writtenDoubleChart (c30rTod5ReflectedDoubleChartIndex i) (actualFillingDoubleReflect d x)) =
        P (c30rTod5WrittenReflectionEquiv i (P.symm (P (D.writtenDoubleChart i x))))
      rw [P.symm_apply_apply,c30rTod5WrittenReflectionEquiv_apply]
      exact congrArg P q.2

namespace C30RTod5NativeReflectionReads
variable {C : ActualPhysicalDoubleChartCover d I SpaceModel}
  {η : ActualFillingDouble d→ActualFillingDouble d}

theorem true_smooth_on_the_same_repacked_atlas (R : C30RTod5NativeReflectionReads C η) :
    let _ : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
    ContMDiff CutModel CutModel ∞ η := by
  intro h
  letI : ChartedSpace SpaceModel (ActualFillingDouble d) := h
  letI : IsManifold CutModel ∞ (ActualFillingDouble d) := C.sameDoubleIsManifold d
  have inA (i : I) : C.chart i∈IsManifold.maximalAtlas CutModel ∞ (ActualFillingDouble d) :=
    IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) (show C.chart i∈range C.chart from ⟨i,rfl⟩)
  intro p
  obtain ⟨i,X⟩ := C.cover p
  let j := R.other i
  have iC : ContMDiffAt CutModel CutModel ∞ (C.chart i) p :=
    contMDiffAt_of_mem_maximalAtlas (inA i) X
  have jC : ContMDiffAt CutModel CutModel ∞ (C.chart j).symm (R.frame i (C.chart i p)) := by
    rw [←(R.reader i p X).2]
    exact contMDiffAt_symm_of_mem_maximalAtlas (inA j) ((C.chart j).map_source (R.reader i p X).1)
  have L : ContMDiff CutModel CutModel ∞ (R.frame i) :=
    contMDiff_iff_contDiff.mpr (R.frame i).contDiff
  apply (jC.comp p (L.contMDiffAt.comp p iC)).congr_of_eventuallyEq
  filter_upwards [(C.chart i).open_source.mem_nhds X] with x X
  change η x=(C.chart j).symm (R.frame i (C.chart i x))
  rw [←(R.reader i x X).2,(C.chart j).left_inv (R.reader i x X).1]

theorem exact_native_linear_read_and_derivative (R : C30RTod5NativeReflectionReads C η)
    (i : I) (x : ActualFillingDouble d) (X : x∈(C.chart i).source) :
    (fun y=>C.chart (R.other i) (η ((C.chart i).symm y)))=ᶠ[𝓝 (C.chart i x)] (R.frame i) ∧
      fderiv ℝ (fun y=>C.chart (R.other i) (η ((C.chart i).symm y))) (C.chart i x)=
        (R.frame i).toContinuousLinearMap := by
  have eq : (fun y=>C.chart (R.other i) (η ((C.chart i).symm y)))=ᶠ[𝓝 (C.chart i x)] (R.frame i) := by
    filter_upwards [(C.chart i).open_target.mem_nhds ((C.chart i).map_source X)] with y Y
    exact (R.reader i ((C.chart i).symm y) ((C.chart i).map_target Y)).2.trans
      (congrArg (R.frame i) ((C.chart i).right_inv Y))
  exact ⟨eq,eq.fderiv_eq.trans (R.frame i).toContinuousLinearMap.fderiv⟩

end C30RTod5NativeReflectionReads

#print axioms ActualFillingOriginalInteriorAndTerminalCharts.repackedNativeReflection
#print axioms C30RTod5NativeReflectionReads.true_smooth_on_the_same_repacked_atlas
#print axioms C30RTod5NativeReflectionReads.exact_native_linear_read_and_derivative
end
end EMClassification.Tod4
