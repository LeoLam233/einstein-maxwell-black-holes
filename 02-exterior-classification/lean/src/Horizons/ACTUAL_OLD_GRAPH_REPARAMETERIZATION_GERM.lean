import TOD6_HORIZON_ACTUAL_CORNER_RECHART_SAME_PHYSICAL_FRONTIER_R2
import TOD2_WEDGE_PHYSICAL_HESSIAN

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

/-- Zero of the old defining equation specifies its actual graph
immersion at its literal old spatial projection. -/
theorem horizon_actual_old_defining_zero_reads_same_immersion
    (b : SpaceModel → ℝ) (u : SpaceTimeModel)
    (h : horizonActualGraphDefining b u = 0) :
    u = normWedgeGraph (fluxBoxFrame 1 (by norm_num)) b (nullAreaGraphProjection u) := by
  let J := fluxBoxFrame 1 (by norm_num)
  let y := J.symm u
  have hu : J y = u := J.apply_symm_apply u
  obtain ⟨h₁,h₂⟩ := nullArea_fluxBoxFrame_one_coords y.1 y.2
  change (J y) 0 = y.1 at h₁
  change nullAreaGraphProjection (J y) = y.2 at h₂
  rw [hu] at h₁ h₂
  change u 0 - b (nullAreaGraphProjection u) = 0 at h
  have hY : y = (b (nullAreaGraphProjection u),nullAreaGraphProjection u) :=
    Prod.ext (h₁.symm.trans (sub_eq_zero.mp h)) h₂.symm
  exact hu.symm.trans (congrArg J hY)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The nonlinear reparameterization is the old graph's spatial
coordinate of the true physical change of chart, not a chosen abstract
map between tangent data. -/
theorem ClassificationInput.ActualHorizonGraphBox.actual_rewritten_horizon_reparameterization
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (q : M) (hq : p ∈ (extChartAt STModel q).source)
    (L : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (b : SpaceModel → ℝ) (x : SpaceModel)
    (hb : ContinuousAt b x)
    (hGraph : ∀ᶠ y in 𝓝 (x,b x),
      (extChartAt STModel q).symm (extChartAt STModel q p+L (y-(x,b x))) ∈ H.HplusClosed ↔
      y.2 = b y.1) :
    let Y := normWedgeGraph (fluxBoxFrame 1 (by norm_num)) D.b
    let X := fun y => extChartAt STModel q p + L ((y,b y)-(x,b x))
    let R := fun v => D.L.symm (H.rechart q p v-extChartAt STModel p p)
    let k := nullAreaGraphProjection ∘ R ∘ X
    (R ∘ X) =ᶠ[𝓝 x] (Y ∘ k) := by
  let η := fun y => (y,b y)
  have heta : Tendsto η (𝓝 x) (𝓝 (x,b x)) := tendsto_id.prodMk_nhds hb.tendsto
  have hF := D.actual_rechosen_affine_defining_frontier q hq L (x,b x)
  filter_upwards [heta.eventually (hF.and hGraph)] with y hy
  have hZ : D.definingInActualTimelikeAffine q L (x,b x) (η y) = 0 :=
    hy.1.mpr (hy.2.mpr rfl)
  exact horizon_actual_old_defining_zero_reads_same_immersion D.b _ hZ

end
end EMClassification
#print axioms EMClassification.horizon_actual_old_defining_zero_reads_same_immersion
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_rewritten_horizon_reparameterization
