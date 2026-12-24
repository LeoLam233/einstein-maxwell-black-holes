import TOD2_FORWARD_KN_ACTUAL_NATIVE_CARTESIAN_MATCH_AT_ANY_ORIGINAL_SCALE_GIVES_PUBLIC_BL_CHART_M19
import TOD2_FORWARD_ACTUAL_OPEN_CHART_BOTH_DERIVATIVES_ARE_MUTUAL_INVERSES_M1

/-! A direct public KN matching constructor for the source manifold,
without requiring a supplied embedding or a manually marked frame.
Those are built from its own genuine inverse chart. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_a_true_inverse_rest_chart_and_the_tensors_are_sufficient_for_the_public_KN_match
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (mag:p.magnetic=0) (N:NormalizesAtEnd H α) :
    let P:=p.toPhysicalConverse
    let U:=knActualShiftedFourCartesianOpen P
    ∀F:ChartDiffeo H.outside (U:Set E),
      (∀z:U,let x:=F.invFun z.val
        let J:=mfderiv STModel STModel F.invFun z.val
        J (eAxis 0)=α • H.T x ∧ ∀u v:E,
          H.g x (J u) (J v)=chartB (knActualCompactWrittenMetric P) z.val u v ∧
          H.F x (J u) (J v)=chartB (knActualCartesianWrittenFaraday P (p.electric*Real.cos θ) (p.electric*Real.sin θ)) z.val u v)→
      MatchesElectricKNAt H p α θ := by
  intro P U F rd
  let f:U→M:=fun z=>F.invFun z.val
  let c:U≃ₜH.outside:=
    { toFun:=fun z=>⟨F.invFun z.val,F.mapsInv z.property⟩
      invFun:=fun x=>⟨F.toFun x.val,F.mapsTo x.property⟩
      left_inv:=fun z=>Subtype.ext (F.right_inv z.property)
      right_inv:=fun x=>Subtype.ext (F.left_inv x.property)
      continuous_toFun:=(continuousOn_iff_continuous_domRestrict.mp F.inv_smooth.continuousOn).subtype_mk _
      continuous_invFun:=(continuousOn_iff_continuous_domRestrict.mp F.smooth.continuousOn).subtype_mk _ }
  have fo:IsOpenEmbedding f:=H.actualOutside_isOpen.isOpenEmbedding_subtypeVal.comp c.isOpenEmbedding
  have d:H.outside=range f:=by
    ext x
    constructor
    · intro hx
      exact ⟨⟨F.toFun x,F.mapsTo hx⟩,F.left_inv hx⟩
    · rintro ⟨z,rfl⟩
      exact F.mapsInv z.property
  let F':ChartDiffeo (range f) (U:Set E):=
    { toFun:=F.toFun
      invFun:=F.invFun
      mapsTo:=fun _ hx=>F.mapsTo (d.symm ▸ hx)
      mapsInv:=fun x hx=>d ▸ F.mapsInv hx
      left_inv:=fun _ hx=>F.left_inv (d.symm ▸ hx)
      right_inv:=fun _ hx=>F.right_inv hx
      smooth:=d ▸ F.smooth
      inv_smooth:=F.inv_smooth }
  have bij (z:U):Bijective (mfderiv STModel STModel F.invFun z.val:E→L[ℝ]E):=by
    have q:=actual_marked_open_chartDiffeo_both_same_derivative_inverses H.outside U H.actualOutside_isOpen U.isOpen F (f z) (F.mapsInv z.property)
    have eg:F.toFun (f z)=z.val:=F.right_inv z.property
    let K:E→L[ℝ]E:=mfderiv STModel STModel F.toFun (f z)
    change LeftInverse (mfderiv STModel STModel F.invFun (F.toFun (f z))) K ∧ RightInverse (mfderiv STModel STModel F.invFun (F.toFun (f z))) K ∧ Bijective K at q
    rw [eg] at q
    exact ⟨q.2.1.injective,q.1.surjective⟩
  let J:U→E≃L[ℝ]E:=fun z=>(LinearEquiv.ofBijective (mfderiv STModel STModel F.invFun z.val:E→L[ℝ]E).toLinearMap (bij z)).toContinuousLinearEquiv
  let north:KNUnitDirection:=⟨![0,0,1],by norm_num [spatialDot,Fin.sum_univ_three]⟩
  let z₀:U:=knActualCartesianWrite P (0,⟨outer P+1,show outer P<outer P+1 from lt_add_one _⟩,north)
  exact kn_actual_original_Cartesian_Kerr_Newman_fields_at_their_actual_scale_give_public_BL_matching p _ _ θ mag rfl rfl H α N f fo d F' z₀ J
    (fun z=>⟨F.right_inv z.property,rfl⟩) (fun _ _=>rfl) (fun z=>(rd z).1.symm)
    (fun z u v=>((rd z).2 u v).1) (fun z u v=>((rd z).2 u v).2)

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_a_true_inverse_rest_chart_and_the_tensors_are_sufficient_for_the_public_KN_match
