import DOC_ACTUAL_FLOWBOX_SMOOTH_FORWARD
import DOC_SWEEP_PHYSICAL_SLOTS_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualGenerator_continuousDirection : ContinuousDirection H.T := by
  intro p
  let e := extChartAt STModel p
  let Ψ := fun a : ℝ × SpaceTimeModel => H.flow.eval a.1 (e.symm a.2)
  let W := (univ : Set ℝ) ×ˢ e.target ∩ Ψ ⁻¹' e.source
  have hB : IsOpen ((univ : Set ℝ) ×ˢ e.target) := isOpen_univ.prod (isOpen_extChartAt_target p)
  have hΨ : ContinuousOn Ψ ((univ : Set ℝ) ×ˢ e.target) :=
    H.flow_smooth.continuous.continuousOn.comp
      (continuous_fst.continuousOn.prodMk
        ((continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn (fun _ ha => ha.2)))
      (fun _ _ => mem_univ _)
  have hW : IsOpen W := hΨ.isOpen_inter_preimage hB (isOpen_extChartAt_source p)
  let F := fun a : ℝ × SpaceTimeModel => e (Ψ a)
  have hF : ContDiffOn ℝ 1 F W := (stationary_written_joint_contDiffOn_top H.flow H.flow_smooth
    p p W (fun _ ha => ha.1.2) (fun x hx => by
      have hh : Ψ x ∈ e.source := hx.2
      simpa only [Ψ,e,extChartAt_source] using hh)).of_le (by simp)
  have hz : MapsTo (fun z : SpaceTimeModel => ((0:ℝ),z)) e.target W := by
    intro z hz
    refine ⟨⟨mem_univ _,hz⟩,?_⟩
    change H.flow.eval 0 (e.symm z) ∈ e.source
    rw [H.flow.zero]
    exact e.map_target hz
  have hPath : Continuous (fun z : SpaceTimeModel => ((0:ℝ),z)) := continuous_const.prodMk continuous_id
  refine ((jointChartDifferential_eval_continuousOn F hW hF (1,0)).comp hPath.continuousOn hz).congr ?_
  intro z hZ
  have hdiff := ((hF (0,z) (hz hZ)).contDiffAt (hW.mem_nhds (hz hZ))).differentiableAt (by decide)
  have he : H.flow.eval 0 (e.symm z) ∈ e.source := by rw [H.flow.zero]; exact e.map_target hZ
  have hRead := actualChartGenerator_eq_timeDerivative H.flow H.T H.complete_generator
    p (e.symm z) 0 he
  dsimp only at hRead
  rw [H.flow.zero] at hRead
  exact hRead.trans (jointChartTimeDifferential_eq_slice F 0 1 z hdiff)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGenerator_continuousDirection
