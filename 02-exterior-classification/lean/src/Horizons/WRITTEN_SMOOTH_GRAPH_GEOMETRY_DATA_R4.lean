import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import TOD6_HORIZON_ACTUAL_AFFINE_METRIC_CONNECTION_SMOOTH_R2
import TOD6_HORIZON_ACTUAL_WRITTEN_GRADIENT_SMOOTH_R4
import TOD6_HORIZON_ACTUAL_CHART_VOLUME_SMOOTH

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

private theorem horizon_graph_smooth_factor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set SpaceTimeModel} {f : SpaceTimeModel → ℝ} (hf : ContDiffOn ℝ ∞ f D)
    (a : F) : ContDiffOn ℝ ∞ (fun x => f x • a) D :=
  hf.smul contDiffOn_const
/-- All regularity data used for the local null graph are read
from one actual smooth graph and one actual Lorentz metric field. -/
theorem horizon_written_smooth_graph_geometry_data
    (G : Cov2) (b : SpaceModel → ℝ) {U : Set SpaceModel} {O : Set SpaceTimeModel}
    (hU : IsOpen U) (hO : IsOpen O) (hb : ContDiffOn ℝ ∞ b U)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) O)
    (hD : ∀ y ∈ O, (G y).det < 0) :
    let X := fun x : SpaceModel => fluxBoxFrame 1 (by norm_num) (b x,x)
    let r := horizonActualGraphDefining b
    let k := chartGradient G r
    let Q := fun y => chartB G y (k y) (k y)
    let κ := fun y => fderiv ℝ Q y (eAxis 0)/2
    let O' := O ∩ (nullAreaGraphProjection ⁻¹' U)
    MapsTo X U O →
    ContDiffOn ℝ ∞ k O' ∧ ContDiffOn ℝ ∞ κ O' ∧
    ∀ i : Fin 3, ContDiffOn ℝ ∞
      (fun x => chartVolumeDensity G (X x)*k (X x) i.succ) U := by
  dsimp only
  intro hX
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun x : SpaceModel => J (b x,x)
  let r := horizonActualGraphDefining b
  let k := chartGradient G r
  let O' := O ∩ (nullAreaGraphProjection ⁻¹' U)
  have hO' : IsOpen O' := hO.inter (hU.preimage nullAreaGraphProjection.continuous)
  have hr : ContDiffOn ℝ ∞ r O' := (show SpaceTimeModel →L[ℝ] ℝ from PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).contDiff.contDiffOn.sub
    (hb.comp nullAreaGraphProjection.contDiff.contDiffOn (fun _ h => h.2))
  have hk : ContDiffOn ℝ ∞ k O' :=
    horizon_written_gradient_smooth_on_regular_domain G hO'
      (fun i j => (hG i j).mono inter_subset_left) (fun y hy => (hD y hy.1).ne) r hr
  have hC : ContDiffOn ℝ ∞ (chartB G) O' := by
    unfold chartB
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact horizon_graph_smooth_factor ((hG i j).mono inter_subset_left) _
  have hQ := (hC.clm_apply hk).clm_apply hk
  let Q := fun y => chartB G y (k y) (k y)
  have hκ : ContDiffOn ℝ ∞ (fun y => fderiv ℝ Q y (eAxis 0)/2) O' :=
    ((hQ.fderiv_of_isOpen hO' (by simp)).clm_apply
    (contDiffOn_const (c:=eAxis 0))).div (contDiffOn_const (c:=(2:ℝ))) (fun _ _ => by norm_num)
  have hXC : ContDiffOn ℝ ∞ X U := J.contDiff.contDiffOn.comp (hb.prodMk contDiffOn_id)
    (fun _ _ => mem_univ _)
  have hX' : MapsTo X U O' := fun x hx => ⟨hX hx,by
    change nullAreaGraphProjection (J (b x,x)) ∈ U
    rw [(nullArea_fluxBoxFrame_one_coords (b x) x).2]
    exact hx⟩
  have hρ := horizon_chartVolume_smooth_on_Lorentz_domain G hG hD
  exact ⟨hk,hκ,fun i => (hρ.comp hXC hX).mul
    ((axisRead i.succ).contDiff.contDiffOn.comp (hk.comp hXC hX') (fun _ _ => mem_univ _))⟩

end
end EMClassification
#print axioms EMClassification.horizon_written_smooth_graph_geometry_data
