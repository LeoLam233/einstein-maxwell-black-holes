import C30RSeatSpin.OriginalPhysicalTheSameUncutZeroGraphPaysItsCanonicalGaussLapseAndAllItsOriginalCountedTailsR2

/-! Both Dirac branches read the normal only at the genuine section
events. A total ambient field can therefore be extended there by the
original orbit projection, without supplying spacetime regularity away
from the graph. The exact original harmonic time is the same height
of this section in the old chart and its literal narrower restriction. -/
namespace EMClassification.Tod4
open Set Function Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.Recovery
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => C30RBase H

def c30rTod2OriginalGraphNormalAmbientValues
    (σ:Q→H.actualOutsideOpen)(ν:∀q:Q,TVec (σ q).val)(x:M):TVec x:=by
  classical
  exact if hx:x∈H.actualOutsideOpen then
    let q:=H.actualOrbitProjection ⟨x,hx⟩
    if h:(σ q).val=x then h ▸ ν q else 0
  else 0

theorem c30rTod2_the_same_original_graph_normal_extension_reads_only_its_actual_section_events
    (σ:Q→H.actualOutsideOpen)(ν:∀q:Q,TVec (σ q).val)
    (sec:∀q,H.actualOrbitProjection (σ q)=q)(q:Q):
    c30rTod2OriginalGraphNormalAmbientValues σ ν (σ q).val=ν q:=by
  classical
  unfold c30rTod2OriginalGraphNormalAmbientValues
  rw [dif_pos (σ q).property]
  change (if h:(σ (H.actualOrbitProjection (σ q))).val=(σ q).val then
    h ▸ ν (H.actualOrbitProjection (σ q)) else 0)=ν q
  rw [sec q]
  simp

theorem c30rTod2_both_original_Dirac_branches_read_the_same_physical_zero_graph_normal_in_the_ambient_tensor
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:D.a=1)(qa:D.electric=Qe.a)(qb:D.magnetic=Qe.b)(qψ:D.twist=Qe.ψ)
    (w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>D.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let ν:=c30rTod5SamePhysicalCanonicalFinalNormal D Qe w
    let g:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel RModel ∞ w →
    (∀p,c30rZeroPhysicalGraphLaw D Qe p (c30rNativeHeight H w p)) →
    ∃η:∀x:M,TVec x,
      (∀q,η (κ q)=ν q) ∧
      (∀q,g (κ q) (η (κ q)) (η (κ q))= -1) ∧
      (∀q v,g (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) ∧
      (∀q, -(g (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q)))=
        c30rTod2ActualFinalCanonicalGaussKillingLapse D Qe w q) ∧
      (∀q,0< -(g (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q)))):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ κ ν g ws law
  obtain ⟨_,sec,nu,orth,_,paid⟩:=
    c30rTod2_the_same_final_Gauss_normal_reads_the_exact_scaled_native_lapse_of_its_original_zero_graph
      D Qe unit qa qb qψ w gap ws law
  let η:=c30rTod2OriginalGraphNormalAmbientValues σ ν
  have same (q:Q):η (κ q)=ν q:=
    c30rTod2_the_same_original_graph_normal_extension_reads_only_its_actual_section_events σ ν sec q
  have read (q:Q): -(g (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q)))=
      c30rTod2ActualFinalCanonicalGaussKillingLapse D Qe w q:=by
    rw [same q]
    rfl
  exact ⟨η,same,fun q=>by rw [same q]; exact nu q,fun q v=>by rw [same q]; exact orth q v,
    read,fun q=>by rw [read q]; exact (paid q).2.1⟩

theorem c30rTod2_the_literally_restricted_original_harmonic_writer_reads_the_same_final_height_used_in_both_Dirac_branches
    (D:RestActualOriginalPhysicalEndReceipt H τ)(unit:D.a=1)
    (w:Q→ℝ)(k eOld:OpenPartialHomeomorph Q SpaceModel)
    (literal:(eOld.symm:SpaceModel→Q)=(k.symm:SpaceModel→Q))(vInf:ℝ):
    let σ:Q→H.actualOutsideOpen:=fun q=>D.product (w q,q)
    (fun x:SpaceModel=>(D.a⁻¹)⁻¹*(D.product.symm (σ (eOld.symm x))).1-vInf)=
      fun x:SpaceModel=>w (k.symm x)-vInf:=by
  intro σ
  funext x
  change (D.a⁻¹)⁻¹*(D.product.symm (D.product (w (eOld.symm x),eOld.symm x))).1-vInf=_
  simp only [D.product.symm_apply_apply,unit,inv_one,one_mul,congrFun literal x]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_original_graph_normal_extension_reads_only_its_actual_section_events
#print axioms EMClassification.Tod4.c30rTod2_both_original_Dirac_branches_read_the_same_physical_zero_graph_normal_in_the_ambient_tensor
#print axioms EMClassification.Tod4.c30rTod2_the_literally_restricted_original_harmonic_writer_reads_the_same_final_height_used_in_both_Dirac_branches
