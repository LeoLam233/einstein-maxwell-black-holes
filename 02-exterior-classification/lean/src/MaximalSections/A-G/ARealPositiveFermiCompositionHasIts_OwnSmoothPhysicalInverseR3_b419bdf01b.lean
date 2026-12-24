import C30RSeatEndsThePhysicalWriterOfThePositiveQuadrantOfEveryOriginalRegisteredGaussianArmHasASmoothFourDimensionalInverseInItsOwnFermiRoomWithoutAdjoiningAMissingVertexR3
import C30RSeatEndsTheFixedNormalExponentialOfTheVerySameMissingArmHasTheIdentityFullPhysicalFourColumnDifferentialAtItsOwnAngularCenter
import C30RTod5OneFiniteCoverOfTheActualMixedAngularComponentPaysTheSameRelativeClockOnItsEntireTrueStationaryTailR3

namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology WedgeEdge ClassificationInput Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => C30RTod5BalancedNormalCoord
local notation "Ω" => (ℝ×ℝ)
local notation "I₄" => 𝓘(ℝ,E)

variable {M S C:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace C] [ChartedSpace Ω C] [IsManifold 𝓘(ℝ,Ω) ∞ C]

theorem c30rTod5_the_original_positive_four_column_map_has_its_real_inverse_in_the_same_euclidean_normal_product
    (F:E→M) (z:E) (smooth:ContMDiffAt I₄ STModel ∞ F z)
    (rank:Injective (mfderiv I₄ STModel F z)) :
    ∃K:OpenPartialHomeomorph E M,z∈K.source∧F=ᶠ[𝓝 z]K∧
      ContMDiffAt I₄ STModel ∞ F z ∧ ContMDiffAt STModel I₄ ∞ K.symm (F z) := by
  let L:E≃L[ℝ]SpaceTimeModel:=ContinuousLinearEquiv.ofFinrankEq (by
    simp [C30RTod5BalancedNormalCoord,SpaceTimeModel,Module.finrank_prod])
  let G:SpaceTimeModel→M:=fun y=>F (L.symm y)
  let r:=L z
  have r0:L.symm r=z:=L.symm_apply_apply z
  have ls:ContMDiff I₄ STModel ∞ (L:E→SpaceTimeModel):=L.toContinuousLinearMap.contDiff.contMDiff
  have ls':ContMDiff STModel I₄ ∞ (L.symm:SpaceTimeModel→E):=L.symm.toContinuousLinearMap.contDiff.contMDiff
  have sz:ContMDiffAt I₄ STModel ∞ F (L.symm r):=r0.symm ▸ smooth
  have sf:ContMDiffAt STModel STModel ∞ G r:=sz.comp r (ls' r)
  have comp:(show SpaceTimeModel→L[ℝ]SpaceTimeModel from mfderiv STModel STModel G r)=
     (show E→L[ℝ]SpaceTimeModel from mfderiv I₄ STModel F z).comp L.symm.toContinuousLinearMap:=by
    have h:=mfderiv_comp r (sz.mdifferentiableAt (by simp)) ((ls' r).mdifferentiableAt (by simp))
    let LF:E→E→L[ℝ]SpaceTimeModel:=fun z=>mfderiv I₄ STModel F z
    let J:SpaceTimeModel→L[ℝ]E:=mfderiv STModel I₄ L.symm r
    have rd:J=L.symm.toContinuousLinearMap:=mfderiv_eq_fderiv.trans L.symm.toContinuousLinearMap.hasFDerivAt.fderiv
    change (show SpaceTimeModel→L[ℝ]SpaceTimeModel from mfderiv STModel STModel G r)=(LF (L.symm r)).comp J at h
    rw [rd,r0] at h
    exact h
  let DG:SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel G r
  let DF:E→L[ℝ]SpaceTimeModel:=mfderiv I₄ STModel F z
  have cg:DG=DF.comp L.symm.toContinuousLinearMap:=comp
  have dF:Injective DF:=rank
  have dG:Injective DG:=by
    rw [cg]
    exact dF.comp L.symm.injective
  have full:PhysicalRegularAt G r:=⟨sf,dG⟩
  obtain ⟨K,kin,eq,_,ks⟩:=a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source G r full
  let B:=L.toHomeomorph.toOpenPartialHomeomorph.trans K
  have atz:G r=F z:=congrArg F r0
  have Bz:z∈B.source:=⟨mem_univ _,kin⟩
  have eb:F=ᶠ[𝓝 z]B:=by
    filter_upwards [L.continuous.continuousAt.tendsto.eventually eq] with p q
    change F p=K (L p)
    simpa only [G,Function.comp_apply,L.symm_apply_apply] using q
  refine ⟨B,Bz,eb,smooth,?_⟩
  have bs:ContMDiffAt STModel STModel ∞ K.symm (F z):=atz ▸ ks
  exact (ls' (K.symm (F z))).comp (F z) bs

/-- A smooth reciprocal reparametrization is followed by the same
registered Fermi exponential. The completed covariant coefficients
extend through the zero plane, while their interpretation as spacetime
pullback, the inverse chart, and the original exterior event are all
asserted solely on the true positive side. -/
theorem c30rTod5_a_real_fermi_normal_composition_has_the_literal_completed_metric_continuity_and_actual_regular_positive_pullback
    (H:ClassificationInput (M:=M) (S:=S)) (J:ℝ→ℝ×C→M) (κ T:ℝ) (i:C)
    (D:ActualNativeGaussianFermiWriter H J κ T i)
    (Z:E→SpaceTimeModel) (z₀:E) (V:Set E) (Vo:IsOpen V) (zV:z₀∈V)
    (smooth:ContDiffOn ℝ ∞ Z V) (same:Z z₀=nativeArmOriginalCenter i)
    (pos:∀ z∈V,0<z.1→0<z.2.1→0<Z z 0 ∧ 0<Z z 1)
    (rank:∀z∈V,Injective (fderiv ℝ Z z)) :
    let p:=nativeArmOriginalCenter i
    let X:=actualArmSpacetimeRead J κ i ∘ D.e
    let F:=X∘Z
    let W:=D.e∘Z
    let g (z:E):E→L[ℝ]E→L[ℝ]ℝ:=
      (chartB D.G (W z)).bilinearComp (fderiv ℝ W z) (fderiv ℝ W z)
    ∃ U:Set E,IsOpen U∧z₀∈U∧U⊆V ∧
      Continuous (fun z:↥U×E=>g z.1.val z.2 z.2) ∧
      Continuous (fun z:↥U×E=>g z.1.val z.2 (1,(-1,0))) ∧
      (∀u v:E,g z₀ u v=chartB D.G p (fderiv ℝ Z z₀ u) (fderiv ℝ Z z₀ v)) ∧
      ∀z∈U,0<z.1→0<z.2.1→F z∈H.outside ∧
        (∃K:OpenPartialHomeomorph E M,z∈K.source∧F=ᶠ[𝓝 z]K∧
          ContMDiffAt I₄ STModel ∞ F z ∧ ContMDiffAt STModel I₄ ∞ K.symm (F z)) ∧
        ∀u v:E,H.g (F z) (mfderiv I₄ STModel F z u) (mfderiv I₄ STModel F z v)=g z u v := by
  classical
  intro p X F W g
  let V₀:=V∩Z ⁻¹' (D.U:Set SpaceTimeModel)
  have vopen:IsOpen V₀:=smooth.continuousOn.isOpen_inter_preimage Vo D.U.isOpen
  have zV₀:z₀∈V₀:=⟨zV,show Z z₀∈D.U from same.symm ▸ D.zero⟩
  have ws:ContDiffOn ℝ ∞ W V₀:=D.regular.comp (smooth.mono inter_subset_left) (fun _ h=>h.2)
  have W₀:W z₀=p:=(congrArg D.e same).trans D.base
  let U:=V₀∩W ⁻¹' (D.O:Set SpaceTimeModel)
  have Uo:IsOpen U:=ws.continuousOn.isOpen_inter_preimage vopen D.O.isOpen
  have zU:z₀∈U:=⟨zV₀,show W z₀∈D.O from W₀.symm ▸ D.center⟩
  have wU:ContDiffOn ℝ ∞ W U:=ws.mono inter_subset_left
  have dC:Continuous (fun z:↥U=>fderiv ℝ W z.val):=by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((wU.contDiffAt (Uo.mem_nhds z.property)).continuousAt_fderiv (by simp)).comp continuous_subtype_val.continuousAt
  have cW:Continuous (fun z:↥U=>W z.val):=continuousOn_iff_continuous_restrict.mp wU.continuousOn
  have slot(i j:Ix4):Continuous (fun z:↥U=>D.G (W z.val) i j):=by
    exact continuousOn_iff_continuous_restrict.mp ((D.differentiable i j).1.continuousOn.comp wU.continuousOn (fun _ h=>h.2))
  have cont(q:↥U×E→E)(cq:Continuous q):Continuous (fun z:↥U×E=>g z.1.val z.2 (q z)):=by
    let A₁ (z:↥U×E):SpaceTimeModel:=fderiv ℝ W z.1.val z.2
    let A₂ (z:↥U×E):SpaceTimeModel:=fderiv ℝ W z.1.val (q z)
    have c₁:Continuous A₁:=(dC.comp continuous_fst).clm_apply continuous_snd
    have c₂:Continuous A₂:=(dC.comp continuous_fst).clm_apply cq
    have term(j k:Ix4):Continuous (fun z:↥U×E=>D.G (W z.1.val) j k*(A₁ z j*A₂ z k)):=
      ((slot j k).comp continuous_fst).mul (((axisRead j).continuous.comp c₁).mul ((axisRead k).continuous.comp c₂))
    change Continuous (fun z:↥U×E=>chartB D.G (W z.1.val) (A₁ z) (A₂ z))
    simp only [chartB_eval,Fin.sum_univ_four]
    repeat first | apply Continuous.add | exact term _ _
  have jet:fderiv ℝ W z₀=fderiv ℝ Z z₀:=by
    have h:=the_actual_fixed_fermi_writer_of_each_named_missing_arm_preserves_the_full_original_four_dimensional_tangent_space_at_its_own_selected_center
       H J κ T i D
    have Zs:DifferentiableAt ℝ Z z₀:=(smooth.contDiffAt (Vo.mem_nhds zV)).differentiableAt (by simp)
    have es:HasFDerivAt D.e (ContinuousLinearMap.id ℝ SpaceTimeModel) (Z z₀):=same.symm ▸ h.1
    exact (by simpa only [ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp] using (es.comp z₀ Zs.hasFDerivAt).fderiv)
  refine ⟨U,Uo,zU,fun _ h=>h.1.1,cont Prod.snd continuous_snd,cont (fun _=>(1,(-1,0))) continuous_const,?_,?_⟩
  · intro u v
    change chartB D.G (W z₀) (fderiv ℝ W z₀ u) (fderiv ℝ W z₀ v)=_
    rw [W₀,jet]
  · intro z hz a b
    obtain ⟨nA,nB⟩:=pos z hz.1.1 a b
    obtain ⟨rr,doc,gram,faraday⟩:=(D.properties (Z z) hz.1.2).2.2 nA nB
    have smZ:ContMDiffAt I₄ STModel ∞ Z z:=(smooth.contDiffAt (Vo.mem_nhds hz.1.1)).contMDiffAt
    have sF:ContMDiffAt I₄ STModel ∞ F z:=rr.1.comp z smZ
    let JF:E→L[ℝ]TVec (F z):=mfderiv I₄ STModel F z
    have mr:Injective JF:=by
      let L:SpaceTimeModel→L[ℝ]TVec (F z):=mfderiv STModel STModel X (Z z)
      let Q:E→L[ℝ]SpaceTimeModel:=mfderiv I₄ STModel Z z
      have h:JF=L.comp Q:=mfderiv_comp z (rr.1.mdifferentiableAt (by simp)) (smZ.mdifferentiableAt (by simp))
      have dZ:Q=fderiv ℝ Z z:=mfderiv_eq_fderiv
      rw [h,dZ]
      exact rr.2.comp (rank z hz.1.1)
    have rawPos:=((D.properties (Z z) hz.1.2).2.1).2 ⟨nA,nB⟩
    let I:=actualArmSpacetimeRead J κ i
    have raw:=D.raw (W z) hz.2 rawPos.1 rawPos.2
    have wS:ContMDiffAt I₄ STModel ∞ W z:=(wU.contDiffAt (Uo.mem_nhds hz)).contMDiffAt
    have mrW:(show E→L[ℝ]SpaceTimeModel from mfderiv I₄ STModel F z)=
      (show SpaceTimeModel→L[ℝ]SpaceTimeModel from mfderiv STModel STModel I (W z)).comp (fderiv ℝ W z):=by
      have pa:=mfderiv_comp (I:=I₄) (I':=STModel) (I'':=STModel) z (raw.1.1.mdifferentiableAt (by simp)) (wS.mdifferentiableAt (by simp))
      let Q:SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel I (W z)
      let P:E→L[ℝ]SpaceTimeModel:=mfderiv I₄ STModel W z
      change (show E→L[ℝ]SpaceTimeModel from mfderiv I₄ STModel F z)=Q.comp P at pa
      have dd:P=fderiv ℝ W z:=mfderiv_eq_fderiv
      exact pa.trans (congrArg Q.comp dd)
    refine ⟨doc,c30rTod5_the_original_positive_four_column_map_has_its_real_inverse_in_the_same_euclidean_normal_product F z sF mr,?_⟩
    intro u v
    let A:=fderiv ℝ W z u
    let B:=fderiv ℝ W z v
    let L:SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel I (W z)
    have rest:H.g (I (W z)) (L A) (L B)=chartB D.G (W z) A B:=by
      calc
       _=chartB (restMassActualNativeSpacetimeTensorPull I H.g) (W z) A B:=
         (Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings H.g I (W z) A B).symm
       _=_:=by rw [chartB_eval,chartB_eval,raw.2.2.1]
    have e:JF=L.comp (fderiv ℝ W z):=mrW
    have applyE(w:E):JF w=L (fderiv ℝ W z w):=
      congrArg (fun V:E→L[ℝ]TVec (F z)=>V w) e
    change H.g (F z) (JF u) (JF v)=g z u v
    rw [applyE u,applyE v]
    exact rest

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_original_positive_four_column_map_has_its_real_inverse_in_the_same_euclidean_normal_product
#print axioms EMClassification.C30RSeatEnds.c30rTod5_a_real_fermi_normal_composition_has_the_literal_completed_metric_continuity_and_actual_regular_positive_pullback
