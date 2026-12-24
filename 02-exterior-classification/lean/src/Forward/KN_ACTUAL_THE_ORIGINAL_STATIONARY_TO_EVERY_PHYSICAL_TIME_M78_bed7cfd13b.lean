import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import integration_tod3.RecoveryActualGlobalSectionProductReadsNativeClockOrbitAndLapseAtEveryPoint
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_a_stationary_scalar_and_the_original_isometric_flow_transport_its_true_metric_dual_and_its_signed_norm_with_no_staticity_of_the_generator
    (H:ClassificationInput (M:=M) (S:=S)) (P:M→ℝ) (x:M) (hx:x∈H.outside) (t:ℝ)
    (sta:∀y∈H.outside,∀s,P (H.flow.eval s y)=P y)
    (pd:MDifferentiableAt STModel RModel P (H.flow.eval t x))
    (w:TVec x) (dual:∀v,mfderiv STModel RModel P x v=H.g x w v):
    let z:=H.flow.eval t x
    let W:=mfderiv STModel STModel (H.flow.eval t) x w
    (∀v,mfderiv STModel RModel P z v=H.g z W v) ∧ H.g z W W=H.g x w w:=by
  intro z W
  let φ:=H.flow.eval t
  let ψ:=H.flow.eval (-t)
  let J:TVec x→L[ℝ]TVec z:=mfderiv STModel STModel φ x
  let I:TVec z→L[ℝ]TVec x:=mfderiv STModel STModel ψ z
  have back:ψ z=x:=by change H.flow.eval (-t) (H.flow.eval t x)=x;rw [←H.flow.add,neg_add_cancel,H.flow.zero]
  have f:MDifferentiableAt STModel STModel φ x:=(H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have d:MDifferentiableAt STModel STModel ψ z:=(H.metric_stationary (-t)).1.contMDiffAt.mdifferentiableAt (by simp)
  have b:MDifferentiableAt STModel STModel φ (ψ z):=by rw [back];exact f
  have right:φ∘ψ=ᶠ[𝓝 z]id:=Eventually.of_forall (fun y=>by
    change H.flow.eval t (H.flow.eval (-t) y)=y
    rw [←H.flow.add,add_neg_cancel,H.flow.zero])
  have dj:=right.mfderiv_eq (I:=STModel) (I':=STModel)
  rw [mfderiv_comp z b d,back,mfderiv_id] at dj
  have onto:Surjective J:=fun v=>⟨I v,congrArg (fun m:TVec z→L[ℝ]TVec z=>m v) dj⟩
  have germ:P∘φ=ᶠ[𝓝 x]P:=(H.actualOutside_isOpen.eventually_mem hx).mono (fun y hy=>sta y hy t)
  have chain:=germ.mfderiv_eq (I:=STModel) (I':=RModel)
  rw [mfderiv_comp x pd f] at chain
  refine ⟨?_,((H.metric_stationary t).2 x w w).symm⟩
  intro v
  obtain ⟨a,rfl⟩:=onto v
  have read:mfderiv STModel RModel P z (J a)=mfderiv STModel RModel P x a:=
    congrArg (fun m:TVec x→L[ℝ]ℝ=>m a) chain
  exact read.trans ((dual a).trans ((H.metric_stationary t).2 x w a))

theorem kn_actual_the_single_true_stationary_section_controls_the_genuine_radial_gradient_and_its_signed_length_on_the_entire_original_DOC
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (L:OrbitSpace H.flow H.outside→ℝ):
    let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    (∀z∈H.outside,MDifferentiableAt STModel RModel P z) →
    (∀q,∃w:TVec (σ q).val,(∀v,mfderiv STModel RModel P (σ q).val v=H.g (σ q).val w v) ∧
      ∃δ>0,H.g (σ q).val w w=δ*L q) →
    ∀x:H.actualOutsideOpen,∃w:TVec x.val,(∀v,mfderiv STModel RModel P x.val v=H.g x.val w v) ∧
      ∃δ>0,H.g x.val w w=δ*L (H.actualOrbitProjection x):=by
  intro P diff measured x
  let q:=H.actualOrbitProjection x
  let a:=(σ q).val
  let t:=(D.product.symm x).1-(D.product.symm (σ q)).1
  have read:H.flow.eval t a=x.val:=actual_recovery_original_product_and_section_give_actual_elapsed_Killing_time H D σ sec x
  have sta(y:M) (hy:y∈H.outside) (s:ℝ):P (H.flow.eval s y)=P y:=
    congrArg (fun z:ℂ=> -(knActualReducedErnstValueAt z).re) (kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D y hy s)
  obtain ⟨v,dv,δ,pos,law⟩:=measured q
  have pd:MDifferentiableAt STModel RModel P (H.flow.eval t a):=by rw [read];exact diff x.val x.property
  have rr:=kn_actual_a_stationary_scalar_and_the_original_isometric_flow_transport_its_true_metric_dual_and_its_signed_norm_with_no_staticity_of_the_generator H P a (σ q).property t sta pd v dv
  let W:=mfderiv STModel STModel (H.flow.eval t) a v
  have dual:∀l,mfderiv STModel RModel P (H.flow.eval t a) l=H.g (H.flow.eval t a) W l:=rr.1
  have norm:H.g (H.flow.eval t a) W W=δ*L q:=rr.2.trans law
  rw [read] at dual norm
  exact ⟨W,dual,δ,pos,norm⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_stationary_scalar_and_the_original_isometric_flow_transport_its_true_metric_dual_and_its_signed_norm_with_no_staticity_of_the_generator
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_single_true_stationary_section_controls_the_genuine_radial_gradient_and_its_signed_length_on_the_entire_original_DOC
