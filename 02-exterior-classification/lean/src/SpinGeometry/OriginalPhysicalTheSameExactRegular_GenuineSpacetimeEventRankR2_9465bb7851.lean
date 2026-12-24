import C30RSeatSpin.OriginalPhysicalTheSameLiteralFiniteSectionRecutHasBothSmoothOrbitDirectionsFromItsOwnSpacetimeInverse
import C30RSeatEndsOneTrueStationaryTranslationOfASignedPhysicalGaussianRoomCarriesItsFullRankAndAllComponentsOfTheOriginalMetricAndMaxwellTensorR3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import C30RSeatSpin.OriginalPhysicalTheSameActualUncutSharpNormalForcesTransverseCrossingOfEachTrueMaterialFibre

/-! Smoothness of the exact positive regular graph chart in both directions
comes from the full physical rank of its old event and the genuine graph
immersion. It does not require a separately chosen smooth inverse of the
spacetime writer or smooth co-rotating stationary labels at the seam. -/
namespace EMClassification.Tod4
open Set Filter Function
open Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

theorem c30rTod2_the_actual_regular_finite_graph_chart_has_both_native_smooth_directions_from_its_own_full_rank_positive_spacetime_events
    (N:RestActualOriginalPhysicalEndReceipt H τ)(w:Q→ℝ)
    (e:OpenPartialHomeomorph Q V)(F:E→M)(h:V→ℝ):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let j:=actualGraphTiltedRepackImmersion h
    let σ:=fun q:Q=>(N.product (w q,q)).val
    ContDiffOn ℝ ∞ h e.target →
    ContMDiff CutModel STModel ∞ σ →
    (∀z∈e.target,PhysicalRegularAt F (j z)) →
    (∀z∈e.target,F (j z)=σ (e.symm z)) →
    ContMDiffOn CutModel CutModel ∞ e e.source ∧
      ContMDiffOn CutModel CutModel ∞ e.symm e.target:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro j σ hs ss reg event
  have back(z:V)(hz:z∈e.target):ContMDiffAt CutModel CutModel ∞ e.symm z:=
    c30rTod5_the_same_literal_positive_old_graph_event_recovers_its_smooth_original_orbit_read_from_its_own_product_inverse
      N w F h e.symm e.target e.open_target z hz hs (reg z hz).1 event
  refine ⟨?_,fun z hz=>(back z hz).contMDiffWithinAt⟩
  intro q qE
  let z:=e q
  let p:=e.symm z
  have zz:z∈e.target:=e.map_source qE
  have qp:p=q:=e.left_inv qE
  let b:=chartAt V p
  have pb:p∈b.source:=mem_chart_source V p
  have btar:b p∈b.target:=b.map_source pb
  let G:=e.symm.trans b
  let g:V→V:=G
  have zo:z∈G.source:=⟨zz,pb⟩
  have bp:g z=b p:=rfl
  have forward:ContMDiffAt CutModel CutModel ∞ b p:=by
    have ext:=contMDiffAt_extChartAt' (I:=CutModel) (n:=∞) pb
    exact ext
  have backward:ContMDiffAt CutModel CutModel ∞ b.symm (g z):=by
    have Ht:g z∈(extChartAt CutModel p).target:=by
      rw [bp]
      change (extChartAt CutModel p) p∈(extChartAt CutModel p).target
      exact (extChartAt CutModel p).map_source (mem_extChartAt_source p)
    exact (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds Ht)
  have gs:ContDiffAt ℝ ∞ g z:=contMDiffAt_iff_contDiffAt.mp (forward.comp z (back z zz))
  have hd:ContDiffAt ℝ ∞ h z:=hs.contDiffAt (e.open_target.mem_nhds zz)
  have js:ContDiffAt ℝ ∞ j z:=actualAxisRepack.symm.contDiff.contDiffAt.comp z (hd.prodMk contDiffAt_id)
  have hit:∀ᶠ x in 𝓝 z,e.symm x∈b.source:=((e.continuousOn_symm z zz).continuousAt (e.open_target.mem_nhds zz)).eventually (b.open_source.mem_nhds pb)
  have agree:F∘j=ᶠ[𝓝 z](σ∘b.symm)∘g:=by
    filter_upwards [e.open_target.mem_nhds zz,hit] with x xE Xb
    change F (j x)=σ (b.symm (b (e.symm x)))
    rw [b.left_inv Xb]
    exact event x xE
  have zb:b.symm (g z)=p:=b.left_inv pb
  have sc:ContMDiffAt CutModel STModel ∞ (σ∘b.symm) (g z):=by
    have σs:ContMDiffAt CutModel STModel ∞ σ (b.symm (g z)):=by rw [zb];exact ss.contMDiffAt
    exact σs.comp (g z) backward
  have jd:DifferentiableAt ℝ j z:=js.differentiableAt (by simp)
  have gg:DifferentiableAt ℝ g z:=gs.differentiableAt (by simp)
  have id:=agree.mfderiv_eq (I:=CutModel) (I':=STModel)
  rw [mfderiv_comp z ((reg z zz).1.mdifferentiableAt (by simp)) jd.mdifferentiableAt,
      mfderiv_comp z (sc.mdifferentiableAt (by simp)) gg.mdifferentiableAt,
      mfderiv_eq_fderiv,mfderiv_eq_fderiv] at id
  have inject:Injective (fderiv ℝ g z):=by
    intro a c eq
    have col(v:V):mfderiv STModel STModel F (j z) (fderiv ℝ j z v)=
        mfderiv CutModel STModel (σ∘b.symm) (g z) (fderiv ℝ g z v):=
      congrArg (fun L:V→L[ℝ]E=>L v) id
    have ev:=congrArg (mfderiv CutModel STModel (σ∘b.symm) (g z)) eq
    have jet:fderiv ℝ j z a=fderiv ℝ j z c:=(reg z zz).2 ((col a).trans (ev.trans (col c).symm))
    change fderiv ℝ (actualGraphTiltedRepackImmersion h) z a=
      fderiv ℝ (actualGraphTiltedRepackImmersion h) z c at jet
    rw [actualGraph_same_tilted_repack_immersion_true_differential h z a (hd.differentiableAt (by simp)),
        actualGraph_same_tilted_repack_immersion_true_differential h z c (hd.differentiableAt (by simp))] at jet
    exact congrArg Prod.snd (actualAxisRepack.symm.injective jet)
  let L:V≃L[ℝ]V:=(LinearEquiv.ofBijective (fderiv ℝ g z).toLinearMap
    ⟨inject,LinearMap.injective_iff_surjective.mp inject⟩).toContinuousLinearEquiv
  have bt:b p∈G.target:=G.map_source zo
  have bz:G.symm (b p)=z:=G.left_inv zo
  have der:HasFDerivAt G L.toContinuousLinearMap (G.symm (b p)):=by
    rw [bz]
    exact gg.hasFDerivAt
  have sm:ContDiffAt ℝ ∞ G (G.symm (b p)):=bz.symm ▸ gs
  have invG:ContMDiffAt CutModel CutModel ∞ G.symm (b p):=
    contMDiffAt_iff_contDiffAt.mpr (G.contDiffAt_symm bt der sm)
  have fc:ContMDiffAt CutModel CutModel ∞ (G.symm∘b) p:=invG.comp p forward
  have same:e=ᶠ[𝓝 p]G.symm∘b:=by
    filter_upwards [b.open_source.mem_nhds pb] with x xx
    change e x=e (b.symm (b x))
    rw [b.left_inv xx]
  exact (qp ▸ (fc.congr_of_eventuallyEq same)).contMDiffWithinAt

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_actual_regular_finite_graph_chart_has_both_native_smooth_directions_from_its_own_full_rank_positive_spacetime_events
