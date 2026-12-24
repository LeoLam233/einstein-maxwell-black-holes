import C30RTod5TheSameSolvedOldExteriorHeightChoosesItsOwnSmoothPaddedTestBetweenTwoFixedGenuinePhysicalTailsR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
open Tod3.StationaryRicci Tod3.RestHarmonic

variable {D:Type*}[TopologicalSpace D][T2Space D][CompactSpace D]
  [ChartedSpace SpaceModel D][IsManifold CutModel ∞ D]

/-- An observer clock from a fixed original retained rim is
registered on the actual compact solved carrier without changing
its physical germ anywhere on the closed buffered room. No
regularity is claimed of the original projection at the join. -/
theorem c30rTod5_a_fixed_old_rim_observer_height_keeps_its_entire_true_native_germ_while_becoming_one_smooth_clock_on_the_actual_filling
    (O K:Set D)(Oo:IsOpen O)(Kc:IsClosed K)(KO:K⊆O)
    (f:D→ℝ)(fs:ContMDiffOn CutModel RModel ∞ f O):
    ∃w:D→ℝ,ContMDiff CutModel RModel ∞ w ∧ (∀x∈K,w=ᶠ[𝓝 x]f) ∧
      ∀x∉O,w=ᶠ[𝓝 x] (fun _=>0):=by
  letI:LocallyCompactSpace D:=ChartedSpace.locallyCompactSpace SpaceModel D
  have split:Disjoint Oᶜ K:=Set.disjoint_left.mpr (fun _ no inside=>no (KO inside))
  obtain ⟨χ,off,onK,hχ⟩:=
    exists_contMDiffMap_zero_one_nhds_of_isClosed CutModel (n:=⊤) Oo.isClosed_compl Kc split
  let w:=fun x=>χ x*f x
  have zero(x:D)(hx:x∉O):w=ᶠ[𝓝 x](fun _=>0):=by
    have E:∀ᶠ y in 𝓝 x,χ y=0:=off.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [E] with y hy
    simp [w,hy]
  refine ⟨w,?_,?_,zero⟩
  · intro x
    by_cases hx:x∈O
    · exact χ.contMDiff.contMDiffAt.mul (fs.contMDiffAt (Oo.mem_nhds hx))
    · exact (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (zero x hx)
  · intro x hx
    have E:∀ᶠ y in 𝓝 x,χ y=1:=onK.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [E] with y hy
    simp [w,hy]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_fixed_old_rim_observer_height_keeps_its_entire_true_native_germ_while_becoming_one_smooth_clock_on_the_actual_filling
