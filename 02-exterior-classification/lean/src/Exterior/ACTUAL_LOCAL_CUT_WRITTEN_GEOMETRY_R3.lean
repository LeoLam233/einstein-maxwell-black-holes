import STATIONARY_WRITTEN_CHART_CORE_R3
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualLocalCut_written_smooth
    (H : ClassificationInput (M:=M) (S:=S)) (p : S) :
    let e := extChartAt CutModel p
    let d := extChartAt STModel (H.cut.inclusion p)
    let q : SpaceModel → M := H.cut.inclusion ∘ e.symm
    let U := e.target ∩ q ⁻¹' d.source
    IsOpen U ∧ e p ∈ U ∧ ContDiffOn ℝ ∞ (d ∘ q) U := by
  let e := extChartAt CutModel p
  let d := extChartAt STModel (H.cut.inclusion p)
  let q : SpaceModel → M := H.cut.inclusion ∘ e.symm
  let U := e.target ∩ q ⁻¹' d.source
  have he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm p
  have hj : ContMDiffOn CutModel STModel ∞ H.cut.inclusion (univ : Set S) :=
    H.cut.smooth.contMDiffOn
  have hq : ContMDiffOn 𝓘(ℝ,SpaceModel) STModel ∞ q e.target :=
    hj.comp he (fun _ _ => mem_univ _)
  have hU : IsOpen U := hq.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target p) (isOpen_extChartAt_source (H.cut.inclusion p))
  refine ⟨hU,?_,?_⟩
  · refine ⟨e.map_source (mem_extChartAt_source p),?_⟩
    change H.cut.inclusion (e.symm (e p)) ∈ d.source
    rw [e.left_inv (mem_extChartAt_source p)]
    exact mem_extChartAt_source (H.cut.inclusion p)
  · have hd : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ d
        (chartAt SpaceTimeModel (H.cut.inclusion p)).source := contMDiffOn_extChartAt
    have hqU : ContMDiffOn 𝓘(ℝ,SpaceModel) STModel ∞ q U :=
      hq.mono (fun _ hz => hz.1)
    have hqTo : MapsTo q U (chartAt SpaceTimeModel (H.cut.inclusion p)).source := by
      intro z hz
      have hz' : q z ∈ d.source := hz.2
      change q z ∈ (chartAt SpaceTimeModel (H.cut.inclusion p)).source
      simpa only [d,extChartAt_source] using hz'
    exact contMDiffOn_iff_contDiffOn.mp (hd.comp hqU hqTo)

theorem ClassificationInput.actualLocalCut_written_deriv
    (H : ClassificationInput (M:=M) (S:=S)) (p : S) (z v : SpaceModel) :
    let e := extChartAt CutModel p
    let d := extChartAt STModel (H.cut.inclusion p)
    let q : SpaceModel → M := H.cut.inclusion ∘ e.symm
    z ∈ e.target → q z ∈ d.source →
      (show SpaceTimeModel from
        mfderiv 𝓘(ℝ,SpaceTimeModel) STModel d.symm (d (q z))
          (fderiv ℝ (d ∘ q) z v)) =
      (show SpaceTimeModel from mfderiv 𝓘(ℝ,SpaceModel) STModel q z v) := by
  dsimp only
  let e := extChartAt CutModel p
  let d := extChartAt STModel (H.cut.inclusion p)
  let q : SpaceModel → M := H.cut.inclusion ∘ e.symm
  intro he hd
  have hei : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel 1 e.symm e.target :=
    contMDiffOn_extChartAt_symm p
  have hEi : MDifferentiableAt 𝓘(ℝ,SpaceModel) CutModel e.symm z :=
    (hei.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds he)).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ,SpaceModel) STModel q z :=
    (H.cut.smooth.contMDiffAt.mdifferentiableAt (by simp)).comp z hEi
  have hdi : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) 1 d
      (chartAt SpaceTimeModel (H.cut.inclusion p)).source := contMDiffOn_extChartAt
  have hdN : (chartAt SpaceTimeModel (H.cut.inclusion p)).source ∈ nhds (q z) := by
    have hn := (isOpen_extChartAt_source (H.cut.inclusion p)).mem_nhds hd
    simpa only [extChartAt_source] using hn
  have hd' : MDifferentiableAt STModel 𝓘(ℝ,SpaceTimeModel) d (q z) :=
    (hdi.contMDiffAt hdN).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z hd' hq
  let J : SpaceModel →L[ℝ] SpaceTimeModel :=
    mfderiv 𝓘(ℝ,SpaceModel) 𝓘(ℝ,SpaceTimeModel) (d ∘ q) z
  have hj : J v = mfderiv STModel 𝓘(ℝ,SpaceTimeModel) d (q z)
      (mfderiv 𝓘(ℝ,SpaceModel) STModel q z v) := by
    exact congrArg (fun F : SpaceModel →L[ℝ] SpaceTimeModel => F v) hc
  have hJF : J v = fderiv ℝ (d ∘ q) z v := by
    change mfderiv 𝓘(ℝ,SpaceModel) 𝓘(ℝ,SpaceTimeModel) (d ∘ q) z v = _
    rw [mfderiv_eq_fderiv]
    rfl
  have h1 := congrArg (fun w : SpaceTimeModel =>
    (show SpaceTimeModel from mfderiv 𝓘(ℝ,SpaceTimeModel) STModel d.symm (d (q z)) w))
    (hJF.symm.trans hj)
  have h2 := physicalTangent_chart_right_inverse_at_source (H.cut.inclusion p) (q z) hd
    (mfderiv 𝓘(ℝ,SpaceModel) STModel q z v)
  exact h1.trans h2
end EMClassification

#print axioms EMClassification.ClassificationInput.actualLocalCut_written_smooth
#print axioms EMClassification.ClassificationInput.actualLocalCut_written_deriv
