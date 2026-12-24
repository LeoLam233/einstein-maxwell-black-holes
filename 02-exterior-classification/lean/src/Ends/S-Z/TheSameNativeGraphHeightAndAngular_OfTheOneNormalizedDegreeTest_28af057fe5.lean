import C30RSeatEndsTheActualUnitStokesIntegralOfTheBareOriginalSpacetimeCountsItsOwnFrozenPositiveBranchesUsingOnlyTheirRepresentedLocalFourFramesAndNoGlobalMaterialOwnershipAssumptionsR3
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Supply the total Borel functions used by the actual finite counting
test, without imposing any hypothetical values or limits at zero radius.
All three restrictions on the material strip are the given physical ones.
The smooth signed height need not be bounded. -/
theorem the_actual_continuous_material_graph_height_and_angular_slope_supply_their_own_Borel_section_and_scalar_writers_on_the_entire_positive_strip_of_the_real_count
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(i:edgeComponents R.sectionSet)
 (D:PhysicalReferenceForOneOriginalMark R i)(r:↥(Ioo (0:ℝ) D.a))(small:r.val<D.use)
 [SecondCountableTopology ↥i.val][MeasurableSpace ↥i.val][BorelSpace ↥i.val]
 (v₀:ℝ×↥i.val→ℝ)(g₀:ℝ×↥i.val→M)
 (hc:ContinuousOn D.h {z|z.1∈Ioo (0:ℝ) r.val})(vc:ContinuousOn v₀ {z|z.1∈Ioo (0:ℝ) r.val})
 (gc:ContinuousOn g₀ {z|z.1∈Ioo (0:ℝ) r.val})
 (gr:∀z:↥(Ioo (0:ℝ) D.a)×↥i.val,z.1.val<r.val→(D.g z).val=g₀ (z.1.val,z.2))
 (der:∀z:ℝ×↥i.val,z.1∈Ioo (0:ℝ) r.val→HasDerivAt (fun s=>D.h (z.1,D.P.eval s z.2)) (v₀ z) 0):
 ∃(G:ℝ×↥i.val→R.sectionSet)(h v:ℝ×↥i.val→ℝ),
   Measurable G ∧ Measurable h ∧ Measurable v ∧
   ContinuousOn h {z|z.1∈Ioo (0:ℝ) r.val} ∧ ContinuousOn v {z|z.1∈Ioo (0:ℝ) r.val} ∧
   (∀z:ℝ×↥i.val,z.1∈Ioo (0:ℝ) r.val→HasDerivAt (fun s=>h (z.1,D.P.eval s z.2)) (v z) 0) ∧
   ∀z:↥(Ioo (0:ℝ) D.a)×↥i.val,z.1.val<r.val→
    (G (z.1.val,z.2)).val=D.g z ∧ h (z.1.val,z.2)=D.h (z.1.val,z.2) ∧ v (z.1.val,z.2)=v₀ (z.1.val,z.2):=by
 classical
 let C:=↥i.val
 let U:Set (ℝ×C):={z|z.1∈Ioo (0:ℝ) r.val}
 have op:IsOpen U:=isOpen_Ioo.preimage continuous_fst
 let src(z:U):↥(Ioo (0:ℝ) D.a)×C:=(⟨z.val.1,z.property.1,z.property.2.trans r.property.2⟩,z.val.2)
 let enter(z:U):R.sectionSet:=⟨D.g (src z),(D.present (src z) (z.property.2.trans small)).1⟩
 let old:R.sectionSet:=⟨R.nonempty.choose,R.nonempty.choose_spec⟩
 have read(z:U):((enter z).val).val=g₀ z.val:=gr (src z) z.property.2
 have raw:Continuous (fun z:U=>((enter z).val).val):=by
  have eq:(fun z:U=>((enter z).val).val)=U.restrict g₀:=funext read
  rw [eq];exact continuousOn_iff_continuous_restrict.mp gc
 have outer:Continuous (fun z:U=>(enter z).val):=continuous_induced_rng.mpr raw
 have ce:Continuous enter:=continuous_induced_rng.mpr outer
 let G:ℝ×C→R.sectionSet:=fun z=>if hz:z∈U then enter ⟨z,hz⟩ else old
 let off(k:ℝ×C→ℝ):ℝ×C→ℝ:=fun z=>if z∈U then k z else 0
 have meas(k:ℝ×C→ℝ)(cs:ContinuousOn k U):Measurable (off k):=by
  exact (continuousOn_iff_continuous_restrict.mp cs).measurable.dite
      (g:=fun _:↥Uᶜ=>(0:ℝ)) measurable_const op.measurableSet
 have mg:Measurable G:=ce.measurable.dite (g:=fun _:↥Uᶜ=>old) measurable_const op.measurableSet
 have eq(k:ℝ×C→ℝ)(z:ℝ×C)(hz:z∈U):off k z=k z:=if_pos hz
 refine ⟨G,off D.h,off v₀,mg,meas _ hc,meas _ vc,hc.congr (fun z hz=>eq _ z hz),vc.congr (fun z hz=>eq _ z hz),?_,?_⟩
 · intro z rz
   rw [eq _ z rz]
   exact (der z rz).congr_of_eventuallyEq (Eventually.of_forall fun s=>eq _ (z.1,D.P.eval s z.2) rz)
 · intro z rz
   have uz:(z.1.val,z.2)∈U:=⟨z.1.property.1,rz⟩
   refine ⟨?_,eq _ _ uz,eq _ _ uz⟩
   dsimp only [G];rw [dif_pos uz]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_continuous_material_graph_height_and_angular_slope_supply_their_own_Borel_section_and_scalar_writers_on_the_entire_positive_strip_of_the_real_count
