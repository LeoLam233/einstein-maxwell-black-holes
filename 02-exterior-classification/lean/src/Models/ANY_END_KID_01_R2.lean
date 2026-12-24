import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import TOD2_ANY_END_KID_PHYSICAL_CONTEXT_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


namespace OriginalKIDEndContext

open scoped ContDiff
noncomputable section

variable (H : OriginalKIDEndContext (M:=M) (S:=S))

abbrev endMap (p : M) := (extChartAt STModel p) ∘ H.selectedEnd.ι
abbrev endMetric := endH H.raw.g H.selectedEnd.ι
abbrev endSecond := endK H.raw.g H.selectedEnd.ι H.selectedEnd.normal

theorem endMap_smooth (p : M) {x : SpaceModel} (hx : H.R < ‖x‖)
    (hp : H.selectedEnd.ι x ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ (1+1) (H.endMap p) x := by
  have ho : IsOpen {y : SpaceModel | H.selectedEnd.R₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hi := H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds (H.beyond_original_radius.trans hx))
  have he : ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (H.selectedEnd.ι x) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)
  exact ((he.comp x hi).contDiffAt).of_le (by simp)

theorem endMetric_germ (p : M) {x : SpaceModel} (hx : H.R < ‖x‖)
    (hp : H.selectedEnd.ι x ∈ (extChartAt STModel p).source) :
    ∀ᶠ y in 𝓝 x, ∀ i j, H.endMetric y i j =
      immersionMetric (coordTensor H.raw.g p) (H.endMap p) y (endUnitAxis i) (endUnitAxis j) := by
  have ho : IsOpen {y : SpaceModel | H.selectedEnd.R₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hne := ho.eventually_mem (H.beyond_original_radius.trans hx)
  have hi := H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds (H.beyond_original_radius.trans hx))
  filter_upwards [hne,hi.continuousAt.eventually ((isOpen_extChartAt_source p).eventually_mem hp)]
    with y hy hy'
  exact endH_read_in_chart H.raw.g H.selectedEnd.ι p hy' (H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds hy))

theorem endMetric_derivative (p : M) {x : SpaceModel} (hx : H.R < ‖x‖)
    (hp : H.selectedEnd.ι x ∈ (extChartAt STModel p).source) (d v w : SpaceModel) :
    immersionDM (coordTensor H.raw.g p) (H.endMap p) x d v w =
      endMatrixPair (endMatrixDiff H.endMetric x d) v w := by
  have he := H.endMetric_germ p hx hp
  have hjet := actualMetricJetAt H.raw.g H.raw.g_smooth p _ ((extChartAt STModel p).map_source hp)
  have hd (i j : Ix3) : DifferentiableAt ℝ (fun y => H.endMetric y i j) x := by
    apply (immersionMetric_diff (j:=H.endMap p) hjet (H.endMap_smooth p hx hp)
      (endUnitAxis i) (endUnitAxis j)).congr_of_eventuallyEq
    exact he.mono fun _ h => h i j
  have heq : (fun y => immersionMetric (coordTensor H.raw.g p) (H.endMap p) y v w) =ᶠ[𝓝 x]
      fun y => endMatrixPair (H.endMetric y) v w := by
    filter_upwards [he] with y hy
    have hh : H.endMetric y = fun i j => immersionMetric (coordTensor H.raw.g p) (H.endMap p)
        y (endUnitAxis i) (endUnitAxis j) := funext fun i => funext fun j => hy i j
    rw [hh]
    exact (endMatrixPair_pullback (chartB (coordTensor H.raw.g p) (H.endMap p y))
      (fderiv ℝ (H.endMap p) y) v w).symm
  rw [immersionDM,heq.fderiv_eq]
  exact endMatrixPair_deriv hd d v w

theorem endA_tangential (p : M) {x : SpaceModel} (hx : H.R < ‖x‖)
    (hp : H.selectedEnd.ι x ∈ (extChartAt STModel p).source) (w v : SpaceModel) :
    chartB (coordTensor H.raw.g p) (H.endMap p x) (fderiv ℝ (H.endMap p) x w)
      (immersionA (coordTensor H.raw.g p) (H.endMap p) x v) =
        endMatrixPair (endMatrixDiff H.endMetric x v) w v -
        endMatrixPair (endMatrixDiff H.endMetric x w) v v / 2 := by
  have hmem : H.endMap p x ∈ (extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  obtain ⟨hg,hdet,hs⟩ := actualRegularWrittenMetric H.raw.g H.raw.g_smooth H.raw.lorentz p
    (Subset.refl _) _ hmem
  rw [immersionA_koszul (j:=H.endMap p) hg hdet hs (H.endMap_smooth p hx hp),
    H.endMetric_derivative p hx hp,H.endMetric_derivative p hx hp]

end
end OriginalKIDEndContext
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.endMetric_derivative
