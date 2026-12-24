import C30RTod5OneOriginalPhysicalZoomReadsAllActualLateExtremeRoofsOnTheirBufferedUncutDepthWindowsAndTheirSameGaussianEvents

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S D:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace D]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- The unscaled native height and the fixed-alpha time may have very
different formulas. When both describe this same literal original spacetime
event on an open germ, injectivity of its original product gives the exact
height relation needed by the nonstationary maximal equation. -/
theorem c30rTod5_the_same_true_fixed_alpha_graph_event_identifies_both_its_native_height_and_its_original_orbit_on_the_whole_physical_germ
    (N:RestActualOriginalPhysicalEndReceipt H τ)(P:OpenPartialHomeomorph (C30RBase H) D)
    (X:E→M)(time:E→ℝ)(q:E→C30RBase H)(r:V→C30RBase H)
    (u:D→ℝ)(w:V→ℝ)(U:Opens V)(O:Opens E)(x:V)(hx:x∈U)(sm:ContDiffAt ℝ ∞ w x):
    let j:=actualGraphTiltedRepackImmersion w
    j x∈O→
    (∀z∈O,X z=(N.product (time z,q z)).val)→
    (∀y∈U,j y∈O→X (j y)=(N.product (u (P (r y)),r y)).val)→
    ∀ᶠ y in 𝓝 x,time (j y)=u (P (q (j y))) ∧ q (j y)=r y:=by
  intro j jx book graph
  have js:ContDiffAt ℝ ∞ j x:=actualAxisRepack.symm.contDiff.contDiffAt.comp x (sm.prodMk contDiffAt_id)
  have ny:∀ᶠ y in 𝓝 x,j y∈O:=js.continuousAt (O.isOpen.mem_nhds jx)
  filter_upwards [U.isOpen.eventually_mem hx,ny] with y hy jo
  have ev:(N.product (time (j y),q (j y))).val=(N.product (u (P (r y)),r y)).val:=
    (book (j y) jo).symm.trans (graph y hy jo)
  have same:=N.product.injective (Subtype.ext ev)
  have qr:q (j y)=r y:=congrArg Prod.snd same
  exact ⟨(congrArg Prod.fst same).trans (congrArg (fun z=>u (P z)) qr.symm),qr⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_fixed_alpha_graph_event_identifies_both_its_native_height_and_its_original_orbit_on_the_whole_physical_germ
