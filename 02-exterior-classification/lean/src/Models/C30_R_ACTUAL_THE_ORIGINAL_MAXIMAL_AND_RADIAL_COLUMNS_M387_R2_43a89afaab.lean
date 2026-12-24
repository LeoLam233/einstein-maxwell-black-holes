import TOD2_FORWARD_KN_ACTUAL_THE_PRESCRIBED_PHYSICAL_SECTION_PRODUCT_HAS_THE_NORMALIZED_ORIGINAL_KILLING_CLOCK_AND_THE_EXACT_THREE_TANGENT_COLUMNS_OF_THE_SAME_TRUE_ZERO_SECTION_M82
import TOD2_FORWARD_KN_ACTUAL_EVERY_NATIVE_SECTION_CHART_OF_THE_ORIGINAL_SMOOTH_GRAPH_HAS_A_REAL_SMOOTH_CLOCK_AND_ITS_TRUE_FOUR_DIFFERENTIALS_AT_EVERY_POINT_NOT_ONLY_THE_CHART_CENTER_M81
import integration_tod3.RestActualNativeADMBookFullWindows
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead

/-! The untransformed maximal graph's lapse and normal are not auxiliary
inputs to classification. Push its actual unit normal through the same
graph-product differential; the zeroth column is the normalized Killing
field and the remaining three columns belong to that very graph. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_registered_original_maximal_graphs_own_foliation_gives_a_physical_unit_normal_with_its_true_measured_Killing_lapse_and_annihilates_all_three_actual_spatial_columns_on_the_same_uncut_section
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {u:OrbitSpace H.flow H.outside→ℝ} {e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K:RestMassActualOneGraphNativeADMBook H τ D u e) (tag:K.hasNativeWindows):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let σ:=fun q=>D.product (u q,q)
    let κ:=fun q=>(σ q).val
    ContMDiff CutModel RModel ∞ u →
    ∃n:(q:OrbitSpace H.flow H.outside)→TVec (κ q),
      (∀q,H.g (κ q) (n q) (n q)= -1) ∧
      (∀q,-H.g (κ q) (D.a⁻¹ • H.T (κ q)) (n q)=K.N q) ∧
      ∀q i,H.g (κ q) (n q) (mfderiv NativeSpaceModel STModel (κ∘(K.atlas.chart q).symm)
        ((K.atlas.chart q) q) (endUnitAxis i))=0 := by
  classical
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro σ κ uc
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  have adapt:W=restMassActualOriginalGraphGlobalProduct D.product u:=by
    change restMassActualOriginalGraphGlobalProduct D.product (fun q=>(D.product.symm (D.product (u q,q))).1)=_
    exact congrArg (restMassActualOriginalGraphGlobalProduct D.product)
      (funext (fun q=>congrArg Prod.fst (D.product.symm_apply_apply (u q,q))))
  have sec(q):H.actualOrbitProjection (σ q)=q:=D.orbit _ _
  have ss:ContMDiff CutModel STModel ∞ σ:=D.productSmooth.comp (uc.prodMk contMDiff_id)
  have center(q:OrbitSpace H.flow H.outside):∃v:TVec (κ q),H.g (κ q) v v= -1 ∧
      -H.g (κ q) (D.a⁻¹ • H.T (κ q)) v=K.N q ∧
      ∀i,H.g (κ q) v (mfderiv NativeSpaceModel STModel (κ∘(K.atlas.chart q).symm) ((K.atlas.chart q) q) (endUnitAxis i))=0:=by
    let a:=K.atlas.chart q
    let x:=a q
    let z:=restTimeWrittenSlice 0 x
    let C:=K.foliation q
    let j:=fun y:E=>(restMassActualProductChartRead W a D.a⁻¹ y).val
    let L:=mfderiv NativeSpaceTimeModel STModel j z
    let n₀:=C.W.normal z
    have qs:q∈a.source:=K.atlas.memSource q
    have xt:x∈a.target:=a.map_source qs
    have ray:restActualGraphProjection z∈a.target:=by rw [rest_actual_graph_projection_slice];exact xt
    have jd:MDifferentiableAt NativeSpaceTimeModel STModel j z:=
      (kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ a z ss (K.smoothCharts.2 q) ray).1.mdifferentiableAt (by simp)
    obtain ⟨same,columns⟩:=kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec a x jd
    have event:j z=κ q:=by change j z=κ (a.symm x) at same;rw [show a.symm x=q from a.left_inv qs] at same;exact same
    have time:L (eAxis 0)=D.a⁻¹ • H.T (j z):=
      kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ a z jd
    obtain ⟨clock,met,_,_,dom,_⟩:=tag q
    have room:z∈C.U:=by rw [dom];exact ray
    have rr:C.W.metric z=restMassActualNativeSpacetimeTensorPull j H.g z:=by
      unfold j;rw [adapt];exact met ray
    have pair(v w:E):H.g (j z) (L v) (L w)=chartB C.W.metric z v w:=by
      let gWritten := restMassActualNativeSpacetimeTensorPull j H.g
      have pull : chartB gWritten z v w=H.g (j z) (L v) (L w) :=
        actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings H.g j z v w
      have vv : chartB gWritten z v w=chartB C.W.metric z v w := by
        have q : C.W.metric z=gWritten z:=rr
        simp only [chartB,q]
      exact pull.symm.trans vv
    have measured:C.W.lapse z=K.N q:=by
      have p:=C.nReads xt
      change K.N (a.symm x)=C.W.lapse (restTimeWrittenSlice C.τ x) at p
      rw [show a.symm x=q from a.left_inv qs,clock] at p
      exact p.symm
    have oriented:-H.g (j z) (D.a⁻¹ • H.T (j z)) (L n₀)=K.N q:=by
      have one:=C.W.lower z room 0
      change chartB C.W.metric z n₀ (eAxis 0)=if (0:Ix4)=0 then -C.W.lapse z else 0 at one
      rw [if_pos rfl,measured] at one
      rw [←time,H.norm_original_g_is_symmetric_at_physical_tangents (j z) (L (eAxis 0)) (L n₀),pair,one,neg_neg]
    have orth(i:Ix3):H.g (j z) (L n₀) (mfderiv NativeSpaceModel STModel (κ∘a.symm) x (endUnitAxis i))=0:=by
      have col:L (eAxis i.succ)=mfderiv NativeSpaceModel STModel (κ∘a.symm) x (endUnitAxis i):=columns i
      rw [←col,pair]
      have d:=C.W.lower z room i.succ
      simpa only [writtenKillingOne,if_neg (Fin.succ_ne_zero i)] using d
    have un:H.g (j z) (L n₀) (L n₀)= -1:=(pair n₀ n₀).trans (C.W.unit z room)
    have out:∃v:TVec (j z),H.g (j z) v v= -1 ∧ -H.g (j z) (D.a⁻¹ • H.T (j z)) v=K.N q ∧
        ∀i,H.g (j z) v (mfderiv NativeSpaceModel STModel (κ∘a.symm) x (endUnitAxis i))=0:=⟨L n₀,un,oriented,orth⟩
    rw [event] at out
    exact out
  choose n un no orth using center
  exact ⟨n,un,no,orth⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_registered_original_maximal_graphs_own_foliation_gives_a_physical_unit_normal_with_its_true_measured_Killing_lapse_and_annihilates_all_three_actual_spatial_columns_on_the_same_uncut_section
