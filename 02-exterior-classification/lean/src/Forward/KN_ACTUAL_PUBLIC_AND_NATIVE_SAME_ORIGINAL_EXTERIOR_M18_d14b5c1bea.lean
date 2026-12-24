import TOD2_FORWARD_KN_ACTUAL_PUBLISHED_MATCH_GIVES_SAME_PHYSICAL_CHART_AND_CO_FINAL_BL_END_M16
import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_ELECTRIC_MATCH_ON_SAME_ORIGINAL_DOC_R3_M7

/-! Write the arbitrary original KN match in its global genuine shifted
Cartesian coordinates. The formula for the BL radius and the complete
first derivative are on the same chart, with both inverses real. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_same_original_public_matching_has_its_actual_global_Cartesian_chart_and_Jacobian
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (C:ActualKNForwardMatchedPair H p α θ) :
    let P:=p.toPhysicalConverse
    let U:=knActualShiftedFourCartesianOpen P
    let V:=knActualPublishedKNOpen p
    let c:=(knActualCartesianWrite P).symm.trans (knActualPublishedBLRead p)
    ∃F:ChartDiffeo H.outside (U:Set E),
      (∀x∈H.outside,(C.toFun x).2.1=‖spatialOf (F.toFun x)‖+P.M)∧
      ∀z:U,C.toFun (F.invFun z.val)=(c z).val ∧
        ∀u:E,(mfderiv STModel KNLocalModel C.toFun (F.invFun z.val)
          (mfderiv STModel STModel F.invFun z.val u):ℝ×ℝ×EuclideanSpace ℝ (Fin 2))=
          mfderiv STModel KNLocalModel ((Subtype.val:V→KNCarrier)∘c) z u := by
  intro P U V c
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let north:KNUnitDirection:=⟨![0,0,1],by norm_num [spatialDot,Fin.sum_univ_three]⟩
  let z₀:U:=knActualCartesianWrite P (0,⟨outer P+1,show outer P<outer P+1 from lt_add_one _⟩,north)
  let u:=originalActualExtendOpenSubtype U z₀
  let v:=originalActualExtendOpenSubtype V (c z₀)
  let h:U→KNCarrier:=Subtype.val∘c
  obtain ⟨au,us,du⟩:=original_actual_extend_open_subtype_value_and_derivative (I:=STModel) U z₀
  obtain ⟨av,vs,_⟩:=original_actual_extend_open_subtype_value_and_derivative (I:=KNLocalModel) V (c z₀)
  obtain ⟨aS,aI⟩:=kn_actual_entire_Cartesian_write_and_inverse_are_smooth P
  obtain ⟨bS,bI⟩:=kn_actual_published_open_read_are_smooth_actual_inverse p
  have cS:ContMDiff STModel KNLocalModel ∞ c:=bS.comp aI
  have cI:ContMDiff KNLocalModel STModel ∞ c.symm:=aS.comp bI
  have hS:ContMDiff STModel KNLocalModel ∞ h:=(contMDiff_subtype_val (I:=KNLocalModel) (U:=V)).comp cS
  have out:MapsTo C.toFun H.outside (V:Set KNCarrier):=fun x X=>(C.read x X).choose
  let f:M→E:=(Subtype.val:U→E)∘(c.symm∘(v∘C.toFun))
  let g:E→M:=C.invFun∘(h∘u)
  have fs (x:M) (X:x∈H.outside):f x=(c.symm (⟨C.toFun x,out X⟩:V)).val:=
    congrArg (fun t:V=>(c.symm t).val) (av ⟨C.toFun x,out X⟩)
  have gs (z:U):g z.val=C.invFun (h z):=congrArg (C.invFun∘h) (au z)
  have G:ContMDiffOn STModel STModel ∞ g (U:Set E):=
    C.inv_smooth.comp (hS.comp_contMDiffOn us) (fun _ _=>(c (u _)).property)
  have F₂:ContMDiffOn STModel STModel ∞ f H.outside:=
    (contMDiff_subtype_val (I:=STModel) (U:=U)).comp_contMDiffOn (cI.comp_contMDiffOn (vs.comp C.smooth out))
  let F:ChartDiffeo H.outside (U:Set E):=
    { toFun:=f
      invFun:=g
      mapsTo:=fun x X=>(fs x X).symm ▸ (c.symm ⟨C.toFun x,out X⟩).property
      mapsInv:=fun z Z=>(gs ⟨z,Z⟩).symm ▸ C.mapsInv (c ⟨z,Z⟩).property
      left_inv:=by
        intro x X
        let y:V:=⟨C.toFun x,out X⟩
        rw [fs x X,gs]
        change C.invFun (c (c.symm y)).val=x
        rw [c.apply_symm_apply]
        exact C.left_inv X
      right_inv:=by
        intro z Z
        let w:U:=⟨z,Z⟩
        change f (g w.val)=w.val
        rw [gs]
        change f (C.invFun (c w).val)=w.val
        rw [fs _ (C.mapsInv (c w).property)]
        have eq:(⟨C.toFun (C.invFun (c w).val),out (C.mapsInv (c w).property)⟩:V)=c w:=Subtype.ext (C.right_inv (c w).property)
        rw [eq,c.symm_apply_apply]
      smooth:=F₂
      inv_smooth:=G }
  refine ⟨F,?_,?_⟩
  · intro x X
    let y:V:=⟨C.toFun x,out X⟩
    let w:=c.symm y
    have pos:(c w).val.2.1=‖spatialOf w.val‖+P.M:=
      (kn_actual_Cartesian_write_reads_time_radius_sphere P w).2.1.trans
        (congrArg (fun z:SpaceModel=>‖z‖+P.M) (kn_actual_shifted_Cartesian_spatial_projection_is_published w.val))
    change (C.toFun x).2.1=‖spatialOf (f x)‖+P.M
    rw [fs x X]
    exact (congrArg (fun t:V=>t.val.2.1) (c.apply_symm_apply y)).symm.trans pos
  · intro z
    have loc (w:U):C.toFun (g w.val)=h w:=(congrArg C.toFun (gs w)).trans (C.right_inv (c w).property)
    refine ⟨loc z,?_⟩
    intro d
    have cd:MDifferentiableAt STModel KNLocalModel C.toFun (g z.val):=
      (C.smooth.contMDiffAt (H.actualOutside_isOpen.mem_nhds (F.mapsInv z.property))).mdifferentiableAt (by simp)
    have gd:MDifferentiableAt STModel STModel g z.val:=(G.contMDiffAt (U.isOpen.mem_nhds z.property)).mdifferentiableAt (by simp)
    have ud:MDifferentiableAt STModel STModel u z.val:=(us.contMDiffAt (U.isOpen.mem_nhds z.property)).mdifferentiableAt (by simp)
    have hd:MDifferentiableAt STModel KNLocalModel h z:=hS.contMDiffAt.mdifferentiableAt (by simp)
    have Eq:C.toFun∘g=ᶠ[𝓝 z.val] h∘u:=(U.isOpen.eventually_mem z.property).mono (fun w W=>
      (loc ⟨w,W⟩).trans (congrArg h (au ⟨w,W⟩).symm))
    let L:=ℝ×ℝ×EuclideanSpace ℝ (Fin 2)
    have a:=mfderiv_comp_apply z.val cd gd d
    have b:=mfderiv_comp_apply_of_eq z.val hd ud (au z) d
    have same:=congrArg (fun q:E→L[ℝ]L=>q d) (Eq.mfderiv_eq (I:=STModel) (I':=KNLocalModel))
    exact a.symm.trans (same.trans (b.trans (congrArg (fun t:E=>(mfderiv STModel KNLocalModel h z t:L)) (du z.val z.property d))))

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_same_original_public_matching_has_its_actual_global_Cartesian_chart_and_Jacobian
