import TOD6_HORIZON_ACTUAL_CORNER_NORMALIZED_PHYS_CHART_CONNECTION
import TOD6_HORIZON_ACTUAL_OLD_GRAPH_REPARAMETERIZATION_GERM
import TOD6_HORIZON_ACTUAL_TOTAL_GEODESIC_TRUE_REPARAM_R2
import TOD6_HORIZON_ACTUAL_CORNER_AFFINE_POSTCOMPOSE_JETS_R3
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_CHART_OVERLAP_SMOOTH
import TOD6_HORIZON_ACTUAL_HESSIAN_CHAIN_LOCAL_REPORT
import TOD6_HORIZON_ACTUAL_WEDGE_AFFINE_GRAPH_IMMERSION_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

set_option maxHeartbeats 1400000 in
/-- Original ordinary null total geodesicity follows the very same
boundary into a new physical height chart. Both uses of recharting
and the nonlinear base reparameterization are kernel-checked separately. -/
theorem ClassificationInput.ActualHorizonGraphBox.actual_same_rewritten_height_totally_geodesic
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (hD : D.OriginalSmoothPhysicalHorizon)
    (q : M) (hq : p ∈ (extChartAt STModel q).source)
    (L : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (hL : Injective L)
    (b : SpaceModel → ℝ) (W : Set SpaceModel) (hW : IsOpen W) (x : SpaceModel) (hx : x ∈ W)
    (hb : ContDiffOn ℝ ∞ b W)
    (hGraph : ∀ᶠ y in 𝓝 (x,b x),
      (extChartAt STModel q).symm (extChartAt STModel q p+L (y-(x,b x))) ∈ H.HplusClosed
        ↔ y.2 = b y.1) :
    let X := fun y => extChartAt STModel q p+L ((y,b y)-(x,b x))
    ∀ u v : SpaceModel, ∃ w : SpaceModel,
      fderiv ℝ X x w = immersionSecond (coordTensor H.g q) X x u v := by
  dsimp only
  let z := extChartAt STModel p p
  let Z := extChartAt STModel q p
  let c := (x,b x)
  let X : SpaceModel → SpaceTimeModel := fun y => Z+L ((y,b y)-c)
  let R₀ := H.rechart q p
  let R := fun v => D.L.symm (R₀ v-z)
  let Y := normWedgeGraph (fluxBoxFrame 1 (by norm_num)) D.b
  let k := nullAreaGraphProjection ∘ R ∘ X
  have hxZ : X x = Z := by simp only [X,c,sub_self,map_zero,add_zero]
  have hRp : R₀ Z = z := H.rechart_val hq p
  have hRz : R Z = 0 := by simp only [R,hRp,sub_self,map_zero]
  have hk₀ : k x = 0 := by simp only [k,Function.comp_apply,hxZ,hRz,map_zero]
  have hB := (hb x hx).contDiffAt (hW.mem_nhds hx)
  have hEq := D.actual_rewritten_horizon_reparameterization q hq L b x hB.continuousAt hGraph
  obtain ⟨U,hU,hUo,hxU⟩ := _root_.mem_nhds_iff.mp hEq
  have hXC (y : SpaceModel) (hy : y ∈ W) : ContDiffAt ℝ ∞ X y :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp y
      ((contDiffAt_id.prodMk ((hb y hy).contDiffAt (hW.mem_nhds hy))).sub contDiffAt_const))
  have hXform : X = fun y => (Z-L c)+L (y,b y) := by
    funext y
    change Z+L ((y,b y)-c) = (Z-L c)+L (y,b y)
    rw [map_sub]
    abel
  have hXI : Injective (fderiv ℝ X x) := by
    rw [hXform]
    exact horizon_actual_corner_affine_graph_differential_injective L (Z-L c) b x
      (hB.differentiableAt (by simp)) hL
  obtain ⟨hRZ,hNearR₀,hRInj₀,hConn₀⟩ := H.actual_corner_normalized_phys_chart_connection p q hq D.L
  have hNearR : ∀ᶠ v in 𝓝 (X x), ContDiffAt ℝ ∞ R v := by
    rw [hxZ]
    exact hNearR₀
  have hKc : ContDiffAt ℝ ∞ k x := by
    have hR' : ContDiffAt ℝ ∞ R (X x) := by rwa [hxZ]
    exact nullAreaGraphProjection.contDiff.contDiffAt.comp x (hR'.comp x (hXC x hx))
  have hNearX : ∀ᶠ y in 𝓝 x, y ∈ W := hW.mem_nhds hx
  have hNearR' := (hXC x hx).continuousAt.tendsto.eventually hNearR
  have hNearK : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ k y := by
    filter_upwards [hNearX,hNearR'] with y hy hRy
    exact nullAreaGraphProjection.contDiff.contDiffAt.comp y (hRy.comp y (hXC y hy))
  obtain ⟨r,hr,hOldB,hOld⟩ := hD
  have hYC (y : SpaceModel) (hy : y ∈ ball (0:SpaceModel) r) : ContDiffAt ℝ ∞ Y y :=
    (fluxBoxFrame 1 (by norm_num)).contDiff.contDiffAt.comp y
      (((hOldB y hy).contDiffAt (isOpen_ball.mem_nhds hy)).prodMk contDiffAt_id)
  have hCen : k x ∈ ball (0:SpaceModel) r := by rw [hk₀]; exact mem_ball_self hr
  have hY0 : ContDiffAt ℝ ∞ Y (k x) := hYC (k x) hCen
  have hBal : ∀ᶠ v in 𝓝 (k x), v ∈ ball (0:SpaceModel) r :=
    isOpen_ball.mem_nhds hCen
  have hNearKball : ∀ᶠ y in 𝓝 x, k y ∈ ball (0:SpaceModel) r :=
    hKc.continuousAt.tendsto.eventually hBal
  have hNearY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y (k y) :=
    hNearKball.mono (fun y hy => hYC (k y) hy)
  have hCX := horizon_actual_hessian_chain_receipt_from_local_differentiability R X x
    (hNearX.mono (fun y hy => (hXC y hy).differentiableAt (by simp)))
    (hNearR'.mono (fun y hy => hy.differentiableAt (by simp)))
  have hCY := horizon_actual_hessian_chain_receipt_from_local_differentiability Y k x
    (hNearK.mono (fun y hy => hy.differentiableAt (by simp)))
    (hNearY.mono (fun y hy => hy.differentiableAt (by simp)))
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  have hRInj : Injective (fderiv ℝ R (X x)) := by rw [hxZ]; exact hRInj₀
  have hConn : ConnectionMap (coordTensor H.g q) G R (X x) := by rw [hxZ]; exact hConn₀
  have hOld' (u v : SpaceModel) :
      ∃ w : SpaceModel, fderiv ℝ Y (k x) w = immersionSecond G Y (k x) u v := by
    rw [hk₀]
    exact (hOld (0:SpaceModel) (mem_ball_self hr)).2.1 u v
  exact horizon_actual_total_geodesic_new_chart_and_parameter (coordTensor H.g q) G X Y R k x
    U hUo hxU hU ((hXC x hx).of_le (by simp)) (hY0.of_le (by simp))
    ((by rwa [hxZ] : ContDiffAt ℝ ∞ R (X x)).of_le (by simp)) (hKc.of_le (by simp))
    hRInj hXI hConn hCX hCY hOld'

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_same_rewritten_height_totally_geodesic


