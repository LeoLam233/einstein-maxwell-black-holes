import integration_tod3.RecoveryActualWholeStaticClassificationFromOriginalForwardSliceDataOnly
import integration_tod3.RestActualOriginalNativeProductHarmonicMetric

/-! One smooth normalization per actual physical point and ordinary
smooth native chart transitions give two-sided smoothness on every
entire native chart. The original inner collars survive moving the
outer cutoff arbitrarily far without changing physical coordinates. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

theorem actual_recovery_native_pointwise_compatibility_gives_every_smooth_inverse_on_whole_orbit_chart
    {B:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
    (A:ActualSpatialMetricAtlas B)
    (tr:∀b c x,x∈(A.chart b).source∩(A.chart c).source→ContDiffAt ℝ ∞ (A.transition b c) (A.chart b x))
    (atQ:∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q q))
    (o:B) : ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart o).symm (A.chart o).target := by
  intro y hy
  let e:=A.chart o
  let q:=e.symm y
  let w:=A.chart q
  let f:=A.transition o q
  have qo:q∈e.source:=e.map_target hy
  have qw:q∈w.source:=A.memSource q
  have ey:e q=y:=e.right_inv hy
  have f0:f y=w q:=rfl
  have reg:ContDiffAt ℝ ∞ f y:=ey ▸ tr o q q ⟨qo,qw⟩
  have wreg:ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (f y):=f0.symm ▸ (atQ q).2
  have near:∀ᶠ z in 𝓝 y,e.symm z∈w.source:=(e.symm.continuousAt hy).eventually (w.open_source.eventually_mem qw)
  have eq:(e.symm:SpaceModel→B)=ᶠ[𝓝 y](w.symm ∘ f):=near.mono fun z hz=>(w.left_inv hz).symm
  exact ((wreg.comp y (contMDiffAt_iff_contDiffAt.mpr reg)).congr_of_eventuallyEq eq).contMDiffWithinAt

def ActualRecoveryOriginalCylinderEnds.moveOuterCutoff {B Ω:Type*} [TopologicalSpace B] [TopologicalSpace Ω]
    {A:ActualSpatialMetricAtlas B} {N:B→ℝ} {outer:SpaceModel→B} {r:ℝ} {k:ℕ}
    (E:ActualRecoveryOriginalCylinderEnds A N outer r k Ω) (R:ℝ) (h:r≤R) :
    ActualRecoveryOriginalCylinderEnds A N outer R k Ω := {E with
      compactCore:=fun t ht n=>E.compactCore t (h.trans ht) n}

#print axioms actual_recovery_native_pointwise_compatibility_gives_every_smooth_inverse_on_whole_orbit_chart
#print axioms ActualRecoveryOriginalCylinderEnds.moveOuterCutoff
end
end EMClassification.Tod3.Recovery
