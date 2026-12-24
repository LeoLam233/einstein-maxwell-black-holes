import integration_tod3.RecoveryActualGlobalSectionProductReadsNativeClockOrbitAndLapseAtEveryPoint

/-! Normalize dτ(T) using the genuine physical section and original flow
before any global spatial coframe, model chart, or positive-static
matching theorem. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_same_original_flow_translates_the_physical_section_clock_and_keeps_its_orbit
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (x:H.actualOutsideOpen) (t:ℝ) :
    ∃z:H.actualOutsideOpen,z.val=H.flow.eval t x.val ∧
      H.actualOrbitProjection z=H.actualOrbitProjection x ∧
      actualRecoveryOriginalSectionClock H D σ z.val=actualRecoveryOriginalSectionClock H D σ x.val+D.a*t := by
  let w:=D.product.symm x
  let z:=D.product (t+w.1,w.2)
  have xw : D.product (w.1,w.2)=x:=D.product.apply_symm_apply x
  have zw:D.product.symm z=(t+w.1,w.2):=D.product.symm_apply_apply _
  have q:H.actualOrbitProjection x=w.2:=by rw [←xw,D.orbit]
  have r:H.actualOrbitProjection z=w.2:=D.orbit _ _
  have st : z.val=H.flow.eval t x.val := by
    calc
      _=H.flow.eval (t+w.1) (D.product (0,w.2)).val:=D.flow _ _
      _=H.flow.eval t (H.flow.eval w.1 (D.product (0,w.2)).val):=H.flow.add _ _ _
      _=_ := congrArg (H.flow.eval t) ((D.flow w.1 w.2).symm.trans (congrArg Subtype.val xw))
  refine ⟨z,st,r.trans q.symm,?_⟩
  change actualRecoveryExtendDOC H 0 _ z.val=actualRecoveryExtendDOC H 0 _ x.val+D.a*t
  rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z,actual_recovery_extended_DOC_read_on_its_physical_source H _ _ x]
  change D.a*((D.product.symm z).1-(D.product.symm (σ (H.actualOrbitProjection z))).1)=
    D.a*(w.1-(D.product.symm (σ (H.actualOrbitProjection x))).1)+D.a*t
  rw [zw,r,q];ring

theorem actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ σ →
    ∀z:H.actualOutsideOpen,let d:TVec z.val→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) z.val
      d (D.a⁻¹ • H.T z.val)=(1:ℝ) := by
  let B:=OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel B := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ B := H.actualOrbitIsManifold
  intro ss z d
  let cl:=actualRecoveryOriginalSectionClock H D σ
  let x:=z.val
  let clk:=fun w:H.actualOutsideOpen=>(D.product.symm w).1
  let qs:=fun w:H.actualOutsideOpen=>(D.product.symm w).2
  have timeC:ContMDiff STModel RModel ∞ clk:=contMDiff_fst.comp D.productInverseSmooth
  have orbC:ContMDiff STModel CutModel ∞ qs:=contMDiff_snd.comp D.productInverseSmooth
  have rd (v:H.actualOutsideOpen) : H.actualOrbitProjection v=qs v := by
    have b:=D.orbit (D.product.symm v).1 (D.product.symm v).2
    rw [Prod.mk.eta,D.product.apply_symm_apply] at b;exact b
  have write:(fun v:H.actualOutsideOpen=>cl v.val)=(fun v=>D.a*(clk v-clk (σ (qs v)))) := by
    funext v
    change actualRecoveryExtendDOC H 0 _ v.val=_
    rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ v]
    change D.a*(clk v-clk (σ (H.actualOrbitProjection v)))=_;rw [rd]
  have sc:ContMDiffAt STModel RModel ∞ cl x := by
    apply (contMDiffAt_subtype_iff (I:=STModel) (I':=RModel) (U:=H.actualOutsideOpen) (f:=cl) (x:=z)).mp
    rw [write]
    exact (contMDiff_const.mul (timeC.sub ((timeC.comp ss).comp orbC))).contMDiffAt
  let c:=fun t:ℝ=>H.flow.eval t x
  have st:cl ∘ c=(fun t:ℝ=>cl x+D.a*t) := funext fun t=>by
    obtain ⟨v,sv,_,cv⟩:=actual_recovery_same_original_flow_translates_the_physical_section_clock_and_keeps_its_orbit H D σ z t
    change cl (H.flow.eval t z.val)=_
    rw [←sv];exact cv
  have z0:c 0=x:=H.flow.zero x
  have dc:MDifferentiableAt RModel STModel c 0:=(H.complete_generator x).1.contMDiffAt.mdifferentiableAt (by simp)
  have ds:MDifferentiableAt STModel RModel cl (c 0):=z0.symm ▸ sc.mdifferentiableAt (by simp)
  let j:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel cl x
  have trueD:fderiv ℝ (cl ∘ c) 0 1=j (H.T x) := by
    rw [←mfderiv_eq_fderiv,mfderiv_comp 0 ds dc]
    change mfderiv STModel RModel cl (c 0) (velocity c 0)=_
    rw [(H.complete_generator x).2 0,z0,H.flow.zero]
    rfl
  have one:HasDerivAt (fun t:ℝ=>cl x+D.a*t) D.a 0:=by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id (0:ℝ)).const_mul D.a).const_add (cl x)
  have fc:DifferentiableAt ℝ (cl ∘ c) 0:=(ds.comp 0 dc).differentiableAt
  have rr:fderiv ℝ (cl ∘ c) 0 1=D.a:=fc.hasFDerivAt.hasDerivAt.unique (st.symm ▸ one)
  have raw:j (H.T x)=D.a:=trueD.symm.trans rr
  change j (D.a⁻¹ • H.T x)=1
  rw [j.map_smul,raw]
  exact inv_mul_cancel₀ D.a0.ne'

#print axioms actual_recovery_same_original_flow_translates_the_physical_section_clock_and_keeps_its_orbit
#print axioms actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model
end
end EMClassification.Tod3.Recovery