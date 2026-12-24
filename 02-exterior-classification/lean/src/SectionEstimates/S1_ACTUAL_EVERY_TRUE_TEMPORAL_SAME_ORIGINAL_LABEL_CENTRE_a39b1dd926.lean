import TOD4_TOD5_S1_ACTUAL_A_TRUE_FUTURE_VERTICAL_CURVE_READS_ITS_SAME_CAUSAL_DIRECTION_IN_ANY_ORIGINAL_OLD_CUT_ROOM
import TOD4_TOD5_S1_ACTUAL_THE_ACTUAL_FIRST_TEMPORAL_PRODUCT_RETAINS_ITS_REPARAMETRIZED_PHYSICAL_JET_AND_INVERSE_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2400000 in
/-- The time chosen on the first finite atlas can be written
at any receiving original label center without changing its
space-time points. Its true full jet and future timelike
vertical survive the physical chart transition. -/
theorem ClassificationInput.actualS1_same_true_temporal_product_recharts_its_full_and_future_physical_jet_at_the_receiving_original_label_center
    (H : ClassificationInput (M:=M) (S:=S)) (m₀ m : M)
    (P : m∈(extChartAt STModel m₀).source)
    (F : SpaceModel×ℝ→SpaceTimeModel) (x : SpaceModel) (t : ℝ) :
    let q := (x,t)
    let E₀ := extChartAt STModel m₀
    let E := extChartAt STModel m
    let z := E₀ m
    let F' := H.rechart m₀ m∘F
    F q=z → (∀ᶠ y in 𝓝 q,ContDiffAt ℝ ∞ F y) →
    Surjective (fderiv ℝ F q) →
    ChartTimelike (coordTensor H.g m₀) (writtenTime H.timeDirection m₀) z (fderiv ℝ F q (0,1)) →
    F' q=E m ∧ (∀ᶠ y in 𝓝 q,ContDiffAt ℝ ∞ F' y) ∧ Surjective (fderiv ℝ F' q) ∧
      ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) (F' q) (fderiv ℝ F' q (0,1)) ∧
      ∀ᶠ y in 𝓝 q,E.symm (F' y)=E₀.symm (F y) := by
  intro q E₀ E z F' C FS Sf T
  let f := H.rechart m₀ m
  have mE : m∈E.source := mem_extChartAt_source m
  have zT : z∈E₀.target := E₀.map_source P
  have C' : f z=E m := H.rechart_val P m
  have sd : ContDiffAt ℝ ∞ f z := by
    apply H.actual_rechart_smooth_on_original_overlap m₀ m zT
    rwa [E₀.left_inv P]
  have cF : Tendsto F (𝓝 q) (𝓝 z) := by rw [←C]; exact FS.self_of_nhds.continuousAt.tendsto
  let B := (chartForward m m).comp (chartBackward m₀ m)
  have Bf (v : SpaceTimeModel) : fderiv ℝ f z v=B v := by
    have D := H.rechart_deriv P mE (chartBackward m₀ m v)
    rwa [chartForward_backward m₀ m P] at D
  have Bsur : Surjective B := by
    intro v
    refine ⟨chartForward m₀ m (chartBackward m m v),?_⟩
    change chartForward m m (chartBackward m₀ m (chartForward m₀ m (chartBackward m m v)))=v
    rw [chartBackward_forward m₀ m P,chartForward_backward m m mE]
  have C'' : F' q=E m := by change f (F q)=E m; rw [C,C']
  have fB : fderiv ℝ f z=B := ContinuousLinearMap.ext Bf
  have FJ : fderiv ℝ F' q=B.comp (fderiv ℝ F q) := by
    have D : HasFDerivAt f B (F q) := by
      rw [C,←fB]
      exact (sd.differentiableAt (by simp)).hasFDerivAt
    exact (D.comp q (FS.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv
  have zS : ∀ᶠ z' in 𝓝 z,z'∈E₀.target∧E₀.symm z'∈E.source := by
    have c : ContinuousAt E₀.symm z :=
      (continuousOn_extChartAt_symm m₀).continuousAt ((isOpen_extChartAt_target m₀).mem_nhds zT)
    have E' : E₀.symm z∈E.source := by rwa [E₀.left_inv P]
    exact ((isOpen_extChartAt_target m₀).eventually_mem zT).and
      (c.tendsto.eventually ((isOpen_extChartAt_source m).mem_nhds E'))
  have near := (cF.eventually zS)
  have FS' : ∀ᶠ y in 𝓝 q,ContDiffAt ℝ ∞ F' y := by
    filter_upwards [near,FS] with y Y D
    exact (H.actual_rechart_smooth_on_original_overlap m₀ m Y.1 Y.2).comp y D
  have sur : Surjective (fderiv ℝ F' q) := by
    rw [FJ]
    exact Bsur.comp Sf
  refine ⟨C'',FS',sur,?_,?_⟩
  · rw [FJ,C'']
    let v := fderiv ℝ F q (0,1)
    have b : chartBackward m m (B v)=chartBackward m₀ m v := by
      change chartBackward m m (chartForward m m (chartBackward m₀ m v))=_
      rw [chartBackward_forward m m mE]
    constructor
    · change chartB (coordTensor H.g m) (E m) (B v) (B v)<0
      rw [chartB_read_at_source H.g m m mE,b]
      exact (chartB_read_at_source H.g m₀ m P v v) ▸ T.1
    · change chartB (coordTensor H.g m) (E m) (B v) (writtenTime H.timeDirection m (E m))<0
      rw [chartB_read_time H.g H.timeDirection m m mE,b]
      exact (chartB_read_time H.g H.timeDirection m₀ m P v) ▸ T.2
  · filter_upwards [near] with y Y
    let k := E₀.symm (F y)
    have k₀ : k∈E₀.source := E₀.map_target Y.1
    have E₀k : E₀ k=F y := E₀.right_inv Y.1
    have fk : f (E₀ k)=E k := H.rechart_val k₀ m
    change E.symm (f (F y))=k
    rw [←E₀k,fk,E.left_inv Y.2]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_true_temporal_product_recharts_its_full_and_future_physical_jet_at_the_receiving_original_label_center

