import C30RTod5TheSameReciprocalFermiCenterHasTheTrueCompletedScreenAndItsOriginalPhysicalPositiveInverse
import C30RSeatEndsTheSameTrueCorotatingDilatedEventReadsBothOriginalPhysicalFourTensorsByExactlyTheComposedNativeJacobianInsideEveryRealPositiveReceivingRoomR3
import integration_tod3.StationaryActualTimeChartBasis
open Set Filter Function Matrix TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryPrimitive Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) ∞ C]

private theorem unitJacFromNative (W:E→E)(x:E)(df:DifferentiableAt ℝ W x)(rank:Injective (fderiv ℝ W x)):
 IsUnit (actualChartJacobian W x).det:=by
 let L:=fderiv ℝ W x
 let A:E≃L[ℝ]E:=(LinearEquiv.ofBijective L.toLinearMap ⟨rank,LinearMap.injective_iff_surjective.mp rank⟩).toContinuousLinearEquiv
 have mat:actualChartJacobian W x=fluxTransferMatrix L:=by
   ext i j;exact (actual_axis_jacobian W x df i j).trans (fluxTransferMatrix_apply L i j).symm
 rw [mat,fluxTransferMatrix_det];exact A.toLinearEquiv.isUnit_det'

/-- The extension is the actual literal pull by the fixed original Fermi chart
and the specified normal reparametrization, for both physical fields.
No sign change or absolute value is applied to the Maxwell two-form.
The physical comparison and invertibility are asserted only where both
normal coordinates are strictly positive. -/
theorem the_same_final_reciprocal_recut_of_a_registered_material_fermi_writer_has_two_smooth_signed_physical_tensor_coefficients_and_the_actual_positive_rank_and_full_field_reading
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)
 (D:ActualNativeGaussianFermiWriter H J κ T i)(Z:E→E)(x:E)(V:Set E)(vo:IsOpen V)(vx:x∈V)
 (smooth:ContDiffOn ℝ ∞ Z V)(full:∀z∈V,Injective (fderiv ℝ Z z))
 (center:Z x=nativeArmOriginalCenter i)
 (pos:∀z∈V,0<z 0→0<z 1→0<Z z 0 ∧ 0<Z z 1):
 let W:=D.e∘Z;let L:=actualArmSpacetimeRead J κ i
 let X:=L∘W;let g:=actualCoordinatePull W D.G;let f:=actualCoordinatePull W D.F
 ∃O:Opens E,x∈O ∧ (∀a b,ContDiffOn ℝ ∞ (fun z=>g z a b) O ∧ ContDiffOn ℝ ∞ (fun z=>f z a b) O) ∧
  (∀z∈O,(g z).det<0) ∧
  (∀a b,g x a b=chartB D.G (nativeArmOriginalCenter i) (fderiv ℝ Z x (eAxis a)) (fderiv ℝ Z x (eAxis b)) ∧
         f x a b=chartB D.F (nativeArmOriginalCenter i) (fderiv ℝ Z x (eAxis a)) (fderiv ℝ Z x (eAxis b))) ∧
  ∀z∈O,0<z 0→0<z 1→PhysicalRegularAt X z ∧ X z∈H.outside ∧
   g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ f z=restMassActualNativeSpacetimeTensorPull X H.F z:=by
 classical
 intro W L X g f
 obtain ⟨N,no,hit,sub,bi⟩:=the_fixed_joint_normal_exponential_of_the_chosen_periodic_arm_is_a_genuine_smooth_chart_and_is_pointwise_the_identity_on_both_signed_axes_including_their_angular_coordinates H J κ T i D
 let V₀:=V∩Z ⁻¹' N
 have v₀open:IsOpen V₀:=smooth.continuousOn.isOpen_inter_preimage vo no
 have v₀x:x∈V₀:=⟨vx,show Z x ∈ N from center.symm ▸ hit⟩
 have ws:ContDiffOn ℝ ∞ W V₀:=D.regular.comp (smooth.mono inter_subset_left) (fun _ h=>sub h.2)
 have wx:W x=nativeArmOriginalCenter i:=(congrArg D.e center).trans D.base
 let O:Opens E:=⟨V₀∩W ⁻¹' (D.O:Set E),ws.continuousOn.isOpen_inter_preimage v₀open D.O.isOpen⟩
 have ox:x∈O:=⟨v₀x,show W x ∈ D.O from wx.symm ▸ D.center⟩
 have wo:ContDiffOn ℝ ∞ W O:=ws.mono inter_subset_left
 have slot (B:Cov2)(sm:∀a b,ContDiffOn ℝ ∞ (fun z=>B z a b) D.O)(a b:Ix4):ContDiffOn ℝ ∞ (fun z=>actualCoordinatePull W B z a b) O:=
   actual_coordinatePull_smoothOn B W O D.O O.isOpen wo (fun _ h=>h.2) sm a b
 have iz(z:E)(zO:z∈O):Injective (fderiv ℝ W z):=by
   obtain ⟨es,bs,_⟩:=bi _ zO.1.2
   let u:=Z z
   have us:u∈D.e.source:=D.source (sub zO.1.2)
   have inv:D.e.symm∘D.e=ᶠ[𝓝 u]id:=Filter.mem_of_superset (D.e.open_source.mem_nhds us) (fun y hy=>D.e.left_inv hy)
   have cd:=fderiv_comp u (bs.differentiableAt (by simp)) (es.differentiableAt (by simp))
   rw [inv.fderiv_eq,fderiv_id] at cd
   have le:LeftInverse (fderiv ℝ D.e.symm (D.e u)) (fderiv ℝ D.e u):=fun v=>congrArg (fun a:E→L[ℝ]E=>a v) cd.symm
   have dz:=(smooth.contDiffAt (vo.mem_nhds zO.1.1)).differentiableAt (by simp)
   change Injective (fderiv ℝ (D.e∘Z) z)
   rw [fderiv_comp z (es.differentiableAt (by simp)) dz];exact le.injective.comp (full z zO.1.1)
 have wp(z:E)(zo:z∈O):DifferentiableAt ℝ W z:=(wo.contDiffAt (O.isOpen.mem_nhds zo)).differentiableAt (by simp)
 have dj:fderiv ℝ W x=fderiv ℝ Z x:=by
   have dZ:=(smooth.contDiffAt (vo.mem_nhds vx)).differentiableAt (by simp)
   have atZ:HasFDerivAt D.e (ContinuousLinearMap.id ℝ E) (Z x):=center.symm ▸
    (the_actual_fixed_fermi_writer_of_each_named_missing_arm_preserves_the_full_original_four_dimensional_tangent_space_at_its_own_selected_center H J κ T i D).1
   simpa only [W,ContinuousLinearMap.id_comp] using (atZ.comp x dZ.hasFDerivAt).fderiv
 have atZero(B:Cov2)(a b:Ix4):actualCoordinatePull W B x a b=chartB B (nativeArmOriginalCenter i) (fderiv ℝ Z x (eAxis a)) (fderiv ℝ Z x (eAxis b)):=by
   rw [actual_coordinatePull_chartB W B x (wp x ox) a b,wx,dj]
 refine ⟨O,ox,fun a b=>⟨slot _ (fun j k=>(D.differentiable j k).1) a b,slot _ (fun j k=>(D.differentiable j k).2) a b⟩,
   fun z zo=>actual_coordinatePull_negative_det D.G W z (D.negative _ zo.2) (unitJacFromNative W z (wp z zo) (iz z zo)),fun a b=>⟨atZero _ a b,atZero _ a b⟩,?_⟩
 intro z zo za zb
 have good:=pos z zo.1.1 za zb
 have inside:=((D.properties _ (sub zo.1.2)).2.1).2 good
 obtain ⟨reg,doc,grav,em⟩:=D.raw (W z) zo.2 inside.1 inside.2
 have wm:MDifferentiableAt NativeSpaceTimeModel STModel W z:=(wp z zo).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
 have fs:ContMDiffAt NativeSpaceTimeModel STModel ∞ X z:=reg.1.comp z (wo.contDiffAt (O.isOpen.mem_nhds zo)).contMDiffAt
 have rk:Injective (mfderiv NativeSpaceTimeModel STModel X z):=by
   rw [show mfderiv NativeSpaceTimeModel STModel X z=(mfderiv NativeSpaceTimeModel STModel L (W z)).comp (mfderiv NativeSpaceTimeModel STModel W z) from mfderiv_comp z (reg.1.mdifferentiableAt (by simp)) wm,mfderiv_eq_fderiv];exact reg.2.comp (iz z zo)
 have physical(B:MetricField M)(G:Cov2)(read:G (W z)=restMassActualNativeSpacetimeTensorPull L B (W z)):actualCoordinatePull W G z=restMassActualNativeSpacetimeTensorPull X B z:=by
   rw [the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut L X B W z (wp z zo) (reg.1.mdifferentiableAt (by simp)) Filter.EventuallyEq.rfl]
   change _ * G (W z) * _=_ * restMassActualNativeSpacetimeTensorPull L B (W z) * _;rw [read]
 exact ⟨⟨fs,rk⟩,doc,physical _ _ grav,physical _ _ em⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_final_reciprocal_recut_of_a_registered_material_fermi_writer_has_two_smooth_signed_physical_tensor_coefficients_and_the_actual_positive_rank_and_full_field_reading
