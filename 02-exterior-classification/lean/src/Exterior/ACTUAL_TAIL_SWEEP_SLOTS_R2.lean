import GEODESIC_ACTUAL_NORMAL_STATION
import DOC_STATIONARY_TRUE_SWEEP_R2
import DOC_ACTUAL_END_RADIAL_FLOOR_TRANSFER
import STATIONARY_WRITTEN_CHART_CORE_R3

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

def tailSweep (w : ℝ × SpaceModel) : M := H.flow.eval w.1 (H.selectedEnd.ι w.2)

def tailWrite (p : M) := extChartAt STModel p ∘ H.tailSweep

def tailSpatial (t : ℝ) (u : SpaceModel) : SpaceModel →L[ℝ] TVec (H.tailSweep (t,u)) :=
  mfderiv CutModel STModel (H.flow.eval t ∘ H.selectedEnd.ι) u

theorem tailCut_diff {u : SpaceModel} (hu : H.R < ‖u‖) :
    MDifferentiableAt CutModel STModel H.selectedEnd.ι u := by
  have hopen : IsOpen {z : SpaceModel | H.selectedEnd.R₀ < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  exact (H.selectedEnd.smooth.contMDiffAt
    (hopen.mem_nhds (H.beyond_original_radius.trans hu))).mdifferentiableAt (by simp)

theorem tailWrite_diff (p : M) {t : ℝ} {u : SpaceModel} (hu : H.R < ‖u‖)
    (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) :
    DifferentiableAt ℝ (H.tailWrite p) (t,u) := by
  have h1 : MDifferentiableAt 𝓘(ℝ,ℝ × SpaceModel) RModel Prod.fst (t,u) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have h2 : MDifferentiableAt 𝓘(ℝ,ℝ × SpaceModel) CutModel Prod.snd (t,u) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have h : MDifferentiableAt 𝓘(ℝ,ℝ × SpaceModel) STModel H.tailSweep (t,u) :=
    (H.flow_smooth.contMDiffAt.mdifferentiableAt (by simp)).comp _
      (h1.prodMk ((H.tailCut_diff hu).comp _ h2))
  have he := mdifferentiableAt_extChartAt (I:=STModel) (x:=p)
    (show H.tailSweep (t,u) ∈ (chartAt SpaceTimeModel p).source from by simpa only [extChartAt_source] using hp)
  exact mdifferentiableAt_iff_differentiableAt.mp (he.comp _ h)

theorem tailWrite_slots (p : M) {t : ℝ} {u : SpaceModel} (hu : H.R < ‖u‖)
    (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) (a : ℝ) (v : SpaceModel) :
    fderiv ℝ (H.tailWrite p) (t,u) (a,v) =
      chartForward p (H.tailSweep (t,u)) (a • H.T (H.tailSweep (t,u)) + H.tailSpatial t u v) := by
  let e := extChartAt STModel p
  have he := mdifferentiableAt_extChartAt (I:=STModel) (x:=p)
    (show H.tailSweep (t,u) ∈ (chartAt SpaceTimeModel p).source from by simpa only [extChartAt_source] using hp)
  have hd := H.tailWrite_diff p hu hp
  have ha : MDifferentiableAt RModel STModel (fun s => H.flow.eval s (H.selectedEnd.ι u)) t :=
    (H.complete_generator (H.selectedEnd.ι u)).1.contMDiffAt.mdifferentiableAt (by simp)
  have hv : MDifferentiableAt CutModel STModel (H.flow.eval t ∘ H.selectedEnd.ι) u :=
    ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)).comp _ (H.tailCut_diff hu)
  have ht1 : fderiv ℝ (H.tailWrite p) (t,u) (1,0) =
      chartForward p (H.tailSweep (t,u)) (H.T (H.tailSweep (t,u))) := by
    rw [← jointChartTimeDifferential_eq_slice _ _ _ _ hd]
    change fderiv ℝ (e ∘ fun s => H.flow.eval s (H.selectedEnd.ι u)) t 1 = _
    rw [← mfderiv_eq_fderiv,mfderiv_comp t he ha]
    exact congrArg (chartForward p (H.tailSweep (t,u))) ((H.complete_generator (H.selectedEnd.ι u)).2 t)
  have hs : fderiv ℝ (H.tailWrite p) (t,u) (0,v) =
      chartForward p (H.tailSweep (t,u)) (H.tailSpatial t u v) := by
    rw [← jointChartSpatialDifferential_eq_slice _ _ _ _ hd]
    change fderiv ℝ (e ∘ (H.flow.eval t ∘ H.selectedEnd.ι)) u v = _
    rw [← mfderiv_eq_fderiv,mfderiv_comp u he hv]
    rfl
  rw [show (a,v) = a • ((1,0) : ℝ × SpaceModel) + (0,v) by ext <;> simp,
    map_add,map_smul,ht1,hs,map_add,map_smul]

theorem tailSpatial_metric (t : ℝ) {u : SpaceModel} (hu : H.R < ‖u‖) (v w : SpaceModel) :
    H.g (H.tailSweep (t,u)) (H.tailSpatial t u v) (H.tailSpatial t u w) =
    H.g (H.selectedEnd.ι u) (mfderiv CutModel STModel H.selectedEnd.ι u v)
      (mfderiv CutModel STModel H.selectedEnd.ι u w) := by
  have hf : MDifferentiableAt STModel STModel (H.flow.eval t) (H.selectedEnd.ι u) :=
    (H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  unfold tailSpatial
  rw [mfderiv_comp u hf (H.tailCut_diff hu)]
  exact ((H.metric_stationary t).2 _ _ _).symm

theorem tailSpatial_floor :
    ∃ D ≥ H.R, ∀ u : SpaceModel, D < ‖u‖ → ∀ (t : ℝ) (v : SpaceModel),
      (1/2:ℝ) * ‖v‖^2 ≤ H.g (H.tailSweep (t,u)) (H.tailSpatial t u v) (H.tailSpatial t u v) := by
  obtain ⟨D,hD,hfloor⟩ := H.actualSelectedEnd_metricFloor
  refine ⟨D,hD,?_⟩
  intro u hu t v
  rw [H.tailSpatial_metric t (hD.trans_lt hu)]
  exact hfloor u hu v

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.tailCut_diff
#print axioms EMClassification.ClassificationInput.tailWrite_diff
#print axioms EMClassification.ClassificationInput.tailWrite_slots
#print axioms EMClassification.ClassificationInput.tailSpatial_metric
#print axioms EMClassification.ClassificationInput.tailSpatial_floor
