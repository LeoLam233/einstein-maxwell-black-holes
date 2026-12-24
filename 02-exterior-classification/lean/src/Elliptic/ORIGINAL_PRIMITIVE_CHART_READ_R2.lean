import TOD4_GLOBAL_ACTUAL_ELECTRIC

/-! Read a real primitive of the actual Maxwell contraction back in
any true chart, using the original Killing generator in the same
coordinate frame. The primitive may live only on an open exterior. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOriginalPrimitive_chartDerivative
    (H : ClassificationInput (M:=M) (S:=S)) (F : MetricField M)
    (f : M → ℝ) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (hf : HasMFDerivAt STModel RModel f ((extChartAt STModel p).symm x)
      (F ((extChartAt STModel p).symm x) (H.T ((extChartAt STModel p).symm x)))) :
    HasFDerivAt (f ∘ (extChartAt STModel p).symm) (physicalOneCoord F H.T p x) x := by
  let e := extChartAt STModel p
  have hE : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) STModel 1 e.symm x :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hx)
  have hMD := (hE.mdifferentiableAt (by simp)).hasMFDerivAt
  exact (hf.comp x hMD).hasFDerivAt

theorem actualOriginalPrimitive_chart_contraction
    (H : ClassificationInput (M:=M) (S:=S)) (F : MetricField M)
    (f : M → ℝ) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (hf : HasMFDerivAt STModel RModel f ((extChartAt STModel p).symm x)
      (F ((extChartAt STModel p).symm x) (H.T ((extChartAt STModel p).symm x)))) (i : Ix4) :
    chartPartial (f ∘ (extChartAt STModel p).symm) x i =
      contractTwo (fun y a => writtenGenerator H.flow p y a) (coordTensor F p) x i := by
  rw [chartPartial,(actualOriginalPrimitive_chartDerivative H F f p x hx hf).fderiv]
  let e := extChartAt STModel p
  let W : SpaceTimeModel → SpaceTimeModel := fun y =>
    mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm y) (H.T (e.symm y))
  have hV : writtenGenerator H.flow p x = W x := writtenGenerator_eq_actual H p x hx
  have h : contractTwo (fun y a => W y a) (coordTensor F p) x i =
      physicalOneCoord F H.T p x (eAxis i) :=
    chartPhysicalContraction_axes H.T F p x hx i
  rw [←h]
  unfold contractTwo
  exact Finset.sum_congr rfl (fun a _ =>
    congrArg (fun q : SpaceTimeModel => q a*coordTensor F p x a i) hV.symm)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalPrimitive_chartDerivative
#print axioms EMClassification.Tod4.actualOriginalPrimitive_chart_contraction
