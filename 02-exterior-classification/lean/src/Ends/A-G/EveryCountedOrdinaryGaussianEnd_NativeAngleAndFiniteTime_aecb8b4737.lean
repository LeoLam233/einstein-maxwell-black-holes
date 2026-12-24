import C30RSeatEndsEveryGenuineSignedOriginalMaterialPrismProducesAllThreeSmoothElectromagneticAndCorrectedTwistPotentialsFromTheSameSpacetimeFieldsAndTheirOwnPhysicalConstants
import C30RSeatEndsTheActuallyNormalizedOrdinaryGeneratorAndItsTrueEinsteinMaxwellTaylorRoomOwnOnePositiveCountingPacketWithTheLiteralSamePhysicalZeroTimeWriterAndNativeLogRadius
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.RestHarmonic Tod3.StationaryRicci WedgeEdge
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Both ordinary cases (κ=0 and κ>0) keep the chosen T-normalized writer.
The positive, actual ADM primitives fix all constants. This statement makes
no substitution of a different receiving angle atlas or another section,
and it is local in the finite affine time as required for the signed room. -/
theorem every_actual_counted_ordinary_end_in_its_own_normalized_gaussian_room_extends_the_same_three_ADM_potentials_at_every_finite_generator_time_without_boundary_or_radial_inputs
    {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)
    (ch:ChartedSpace (ℝ×ℝ) ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N κ):
    letI:ChartedSpace (ℝ×ℝ) ↥c.val:=ch
    let Q:=if up then H else H.horizonTimeReverse
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
    ∀ (t:ℝ)(y:↥c.val),let e:=chartAt (ℝ×ℝ) y
      let X:=fun x:ℝ×(ℝ×(ℝ×ℝ))=>J x.1 (x.2.1,e.symm x.2.2)
      ∃w>0,∃δ>0,let O:=Metric.ball (t,e y) δ
        ∃ a b ψ:ℝ×(ℝ×(ℝ×ℝ))→ℝ,
          ContDiffOn ℝ ∞ a (Ioo (-w) w×ˢO) ∧ ContDiffOn ℝ ∞ b (Ioo (-w) w×ˢO) ∧
          ContDiffOn ℝ ∞ ψ (Ioo (-w) w×ˢO) ∧ EqOn a (adm.electric∘X) (Ioo (0:ℝ) w×ˢO) ∧
          EqOn b (adm.magnetic∘X) (Ioo (0:ℝ) w×ˢO) ∧ EqOn ψ (adm.twist∘X) (Ioo (0:ℝ) w×ˢO):=by
  letI:ChartedSpace (ℝ×ℝ) ↥c.val:=ch
  intro Q J t y e X
  let Z:=ℝ×(ℝ×ℝ)
  let z₀:Z:=(t,e y)
  let p:=V (t,e.symm (e y))
  obtain ⟨A,O,oo,xo,_,_,reg⟩:=(model.2.2.2.1 t y).1
  obtain ⟨U,uu,yu,_,a,ap,_,_,positive⟩:=model.1 y
  have room:IsOpen (O∩(fun x:ℝ×Z=>x.2.2) ⁻¹' U):=oo.inter (uu.preimage (continuous_snd.comp continuous_snd))
  have origin:(0,z₀)∈O∩(fun x:ℝ×Z=>x.2.2) ⁻¹' U:=⟨xo,yu⟩
  obtain ⟨A₀,hA,B₀,hB,box⟩:=mem_nhds_prod_iff.mp (room.mem_nhds origin)
  obtain ⟨k,kp,hk⟩:=Metric.mem_nhds_iff.mp hA
  obtain ⟨δ,dp,hd⟩:=Metric.mem_nhds_iff.mp hB
  let w:=min k a
  have wp:0<w:=lt_min kp ap
  let O':=Metric.ball z₀ δ
  have symmRoom: Ioo (-w) w×ˢ O'⊆O∩(fun x:ℝ×Z=>x.2.2) ⁻¹' U:=by
    intro x hx
    have h:|x.1|<w:=abs_lt.mpr hx.1
    have ball:x.1∈Metric.ball (0:ℝ) k:=by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using h.trans_le (min_le_left k a)
    exact box ⟨hk ball,hd hx.2⟩
  have incl: Ioo (0:ℝ) w×ˢ O'⊆Ioo (-w) w×ˢ O':=fun x hx=>⟨⟨lt_trans (neg_lt_zero.mpr wp) hx.1.1,hx.1.2⟩,hx.2⟩
  refine ⟨w,wp,δ,dp,?_⟩
  apply every_genuine_signed_original_material_prism_extends_the_three_actual_ernst_potentials_of_its_same_physical_ADM_receipt_without_radial_data_or_additive_constants H adm X O' Metric.isOpen_ball (convex_ball _ _).isPreconnected z₀ (Metric.mem_ball_self dp) w wp p
  · intro x hx
    exact (reg x (symmRoom hx).1).2.1.contMDiffWithinAt
  · intro x hx;exact (reg x (symmRoom hx).1).1
  · intro x hx
    exact positive x.1 ⟨hx.1.1,hx.1.2.trans_le (min_le_right k a)⟩ x.2.2 (symmRoom (incl hx)).2 x.2.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_counted_ordinary_end_in_its_own_normalized_gaussian_room_extends_the_same_three_ADM_potentials_at_every_finite_generator_time_without_boundary_or_radial_inputs
