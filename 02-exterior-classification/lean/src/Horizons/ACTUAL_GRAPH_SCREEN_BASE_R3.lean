import NULL_AREA_DIVERGENCE_TRACE_R2
import HORIZON_GRADIENT_HESSIAN_SYMMETRY_R3
import TOD6_HORIZON_ACTUAL_SCREEN_C1_GERM_R4
import TOD6_HORIZON_ACTUAL_GRAPH_TANGENT_DEFINING_KERNEL
import TOD6_HORIZON_ACTUAL_GRAPH_NULL_PREGEODESIC_R3

open Set Filter Function Matrix
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def actualHorizonScreenImmersion (b : SpaceModel → ℝ) (x : SpaceModel) : SpaceTimeModel :=
  fluxBoxFrame 1 (by norm_num) (b x,x)
def actualHorizonScreenNormal (G : Cov2) (b : SpaceModel → ℝ) :
    SpaceTimeModel → SpaceTimeModel := chartGradient G (horizonActualGraphDefining b)

structure ActualHorizonScreenBase (G : Cov2) (b : SpaceModel → ℝ) (x : SpaceModel) : Prop where
  smoothI : ContDiffAt ℝ (1+1) (actualHorizonScreenImmersion b) x
  vert : chartB G (actualHorizonScreenImmersion b x)
    (actualHorizonScreenNormal G b (actualHorizonScreenImmersion b x)) (eAxis 0) ≠ 0
  tangent : ∀ v, chartB G (actualHorizonScreenImmersion b x)
    (actualHorizonScreenNormal G b (actualHorizonScreenImmersion b x)) v = 0 →
      ∃ a : SpaceModel, fderiv ℝ (actualHorizonScreenImmersion b) x a = v
  selfAdjoint : let X := actualHorizonScreenImmersion b x
    let A := chartCovariantVectorSlot G (actualHorizonScreenNormal G b) X
    ∀ u v, chartB G X (A u) v = chartB G X (A v) u

theorem actual_horizon_screen_base (G : Cov2) (b : SpaceModel → ℝ) {x : SpaceModel}
    (hb : ContDiffAt ℝ (1+1) b x)
    (hM : MetricConnectionAt G (actualHorizonScreenImmersion b x))
    (hNear : ∀ᶠ y in 𝓝 (actualHorizonScreenImmersion b x), MetricConnectionAt G y)
    (hK : ContDiffAt ℝ (1+1) (actualHorizonScreenNormal G b) (actualHorizonScreenImmersion b x))
    (hUnits : ∀ᶠ y in 𝓝 (actualHorizonScreenImmersion b x), IsUnit (G y).det) :
    ActualHorizonScreenBase G b x := by
  let X := actualHorizonScreenImmersion b
  let y₀ := X x
  let r := horizonActualGraphDefining b
  let k := actualHorizonScreenNormal G b
  let A := chartCovariantVectorSlot G k
  let B := chartB G y₀
  have hbD := hb.differentiableAt (by norm_num)
  have hX : ContDiffAt ℝ (1+1) X x :=
    (fluxBoxFrame 1 (by norm_num)).contDiff.contDiffAt.comp x (hb.prodMk contDiffAt_id)
  have hUnit₀ := hUnits.self_of_nhds
  have hGrad₀ (w : SpaceTimeModel) : B (k y₀) w = fderiv ℝ r y₀ w :=
    (hM.symm _ _).trans (chartGradient_pair G r y₀ w hUnit₀)
  have hE : B (k y₀) (eAxis 0) ≠ 0 := by
    rw [hGrad₀]
    have hVert : fderiv ℝ r y₀ (eAxis 0) = 1 :=
      horizon_graph_gradient_defining_vertical_unit b x hbD
    exact fun h0 => one_ne_zero (hVert.symm.trans h0)
  have hT (v : SpaceTimeModel) (hv : B (k y₀) v = 0) :
      ∃ a : SpaceModel, fderiv ℝ X x a = v :=
    (horizon_written_graph_tangent_iff_defining_kernel b hbD v).mpr
      ((hGrad₀ v).symm.trans hv)
  have hR : ContDiffAt ℝ (1+1) r y₀ := by
    have hπ := (nullArea_fluxBoxFrame_one_coords (b x) x).2
    have hh : ContDiffAt ℝ (1+1) b (nullAreaGraphProjection y₀) := hπ.symm ▸ hb
    exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).contDiff.contDiffAt.sub
      (hh.comp y₀ nullAreaGraphProjection.contDiff.contDiffAt)
  have hGerm : ∀ᶠ y in 𝓝 y₀, ∀ v, chartB G y (k y) v = fderiv ℝ r y v :=
    (hNear.and hUnits).mono (fun y hy v => (hy.1.symm _ _).trans (chartGradient_pair G r y v hy.2))
  have hSelf : ∀ u v, B (A y₀ u) v = B (A y₀ v) u :=
    fun u v => chartGradient_covariant_symmetric (G := G) (x := y₀) hM (φ := r) hR (K := k) (hK.differentiableAt (by norm_num)) hGerm u v
  exact ⟨hX,hE,hT,hSelf⟩

end
end EMClassification
#print axioms EMClassification.actual_horizon_screen_base