import RAY_ACTUAL_PHASE_JET_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)}
    {z : M × SpaceTimeModel} {c d : ℝ → M × SpaceTimeModel}
    {J P K Q : SpaceTimeModel}

theorem PhaseJet.congr (h : H.PhaseJet z J P c) (he : d =ᶠ[𝓝 0] c) :
    H.PhaseJet z J P d := by
  refine ⟨he.eq_of_nhds.trans h.val,h.cont.congr (he.symm.fun_comp Prod.fst),?_⟩
  intro p hp
  obtain ⟨w,hw,hJ,hP⟩ := h.read p hp
  exact ⟨w,hw.congr_of_eventuallyEq (he.fun_comp _),hJ,hP⟩

theorem PhaseJet.unique (h : H.PhaseJet z J P c) (g : H.PhaseJet z K Q c) :
    J = K ∧ P = Q := by
  let p := z.1
  have hp : z.1 ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  obtain ⟨w,hw,hJ,hP⟩ := h.read p hp
  obtain ⟨v,hv,hK,hQ⟩ := g.read p hp
  have he := hw.unique hv
  have heJ : chartForward p z.1 J = chartForward p z.1 K :=
    hJ.symm.trans ((congrArg Prod.fst he).trans hK)
  have heP : chartForward p z.1 P = chartForward p z.1 Q :=
    hP.symm.trans ((congrArg (covVariation (coordTensor H.g p) (phaseIn p z)) he).trans hQ)
  have hin : Injective (chartForward p z.1) := by
    intro X Y e
    have hxy := congrArg (chartBackward p z.1) e
    simpa only [chartBackward_forward p z.1 hp] using hxy
  exact ⟨hin heJ,hin heP⟩

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.PhaseJet.congr
#print axioms EMClassification.ClassificationInput.PhaseJet.unique
