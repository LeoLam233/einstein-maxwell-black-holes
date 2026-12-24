import integration_tod3.RecoveryActualTrueGlobalMPChartFromOrbitAndStaticClock
import integration_tod3.RecoveryActualCylindersAllPunctures
import integration_tod3.RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin
import integration_tod3.RestActualOriginalTailActualInverseGerm

/-! The continuous punctured-domain bijection from all actual ends
upgrades to an actual native smooth orbit chart by the locally
developed coframe alone. No smooth inverse identification is assumed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Topology SpinClifford Tod4 RestHarmonic
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

theorem actual_recovery_native_spatial_full_rank_jet_invertible
    (f : SpaceModel→SpaceModel) (x : SpaceModel) (cs : ContDiffAt ℝ ∞ f x)
    (det : IsUnit (actualNativeSpatialJacobian f x).det) :
    ∃ D : SpaceModel≃L[ℝ]SpaceModel,HasFDerivAt f D.toContinuousLinearMap x := by
  let L := fderiv ℝ f x
  let J := actualNativeSpatialJacobian f x
  have b : Function.Injective L.toLinearMap := by
    intro v w he
    have mv : J.mulVec (fun i=>v i)=J.mulVec (fun i=>w i) := by
      rw [show J.mulVec (fun i=>v i)=fun i=>L v i from actual_spatial_transfer_vector L v,
        show J.mulVec (fun i=>w i)=fun i=>L w i from actual_spatial_transfer_vector L w]
      exact congrArg (fun z:SpaceModel=>fun i:Ix3=>z i) he
    have t := congrArg (fun q=>J⁻¹.mulVec q) mv
    have inv : J⁻¹*J=1 := Matrix.nonsing_inv_mul J det
    simp only [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec] at t
    exact PiLp.ext fun i=>congrFun t i
  let D := (LinearEquiv.ofBijective L.toLinearMap ⟨b,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=L.toLinearMap) rfl).mp b⟩).toContinuousLinearEquiv
  exact ⟨D,(cs.differentiableAt (by simp)).hasFDerivAt⟩

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
variable {I : Type*} [Finite I]

theorem actual_recovery_punctured_homeomorphism_from_regular_development_is_native_diffeomorphism
    (p : I→SpaceModel) (b : B) (Y : B→SpaceModel) (F : B≃ₜEndAvoid p) (read : ∀x,(F x).val=Y x)
    (native : ∀x:B,∃ w : OpenPartialHomeomorph B SpaceModel,x∈w.source ∧
      ContMDiffAt CutModel NativeSpaceModel ∞ w x ∧ ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (w x) ∧
      ContDiffAt ℝ ∞ (Y ∘ w.symm) (w x) ∧ IsUnit (actualNativeSpatialJacobian (Y ∘ w.symm) (w x)).det) :
    ∃ e : OpenPartialHomeomorph B SpaceModel,e.source=univ ∧ e.target=(range p)ᶜ ∧
      (∀x,e x=Y x) ∧ ContMDiffOn CutModel NativeSpaceModel ∞ e e.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target := by
  let _ : Nonempty B := ⟨b⟩
  let U : Set SpaceModel := (range p)ᶜ
  have op : IsOpen U := (finite_range p).isClosed.isOpen_compl
  let g : B→SpaceModel := fun x=>(F x).val
  have emb : IsOpenEmbedding g := op.isOpenEmbedding_subtypeVal.comp F.isOpenEmbedding
  let e := emb.toOpenPartialHomeomorph g
  have ez : ∀x,e x=Y x := fun x=>(congrFun (emb.toOpenPartialHomeomorph_apply g) x).trans (read x)
  have src : e.source=univ := emb.toOpenPartialHomeomorph_source _
  have into : e.target=U := by
    rw [show e.target=range g from emb.toOpenPartialHomeomorph_target _]
    ext y
    exact ⟨fun ⟨w,hw⟩=>hw ▸ (F w).property,fun hy=>⟨F.symm ⟨y,hy⟩,congrArg Subtype.val (F.apply_symm_apply _)⟩⟩
  refine ⟨e,src,into,ez,?_,?_⟩
  · intro x _
    obtain ⟨w,wx,fw,_,cs,_⟩ := native x
    have ev : e=ᶠ[𝓝 x]((Y ∘ w.symm) ∘ w) := (w.open_source.eventually_mem wx).mono (fun z hz=>by
      change e z=Y (w.symm (w z))
      rw [w.left_inv hz,ez])
    exact (((contMDiffAt_iff_contDiffAt.mpr cs).comp x fw).congr_of_eventuallyEq ev).contMDiffWithinAt
  · intro y hy
    let x := e.symm y
    obtain ⟨w,wx,_fw,wi,cs,det⟩ := native x
    let u := w ∘ e.symm
    let f := Y ∘ w.symm
    have ec : ContinuousAt e.symm y := e.symm.continuousAt hy
    have wc : Tendsto (w : B→SpaceModel) (𝓝 (e.symm y)) (𝓝 (w (e.symm y))) := w.continuousAt wx
    have uc : ContinuousAt u y := Filter.Tendsto.comp (g:=(w : B→SpaceModel)) (f:=(e.symm : SpaceModel→B)) wc ec
    have reg := actual_recovery_native_spatial_full_rank_jet_invertible f (u y) cs det
    obtain ⟨J,dJ⟩ := reg
    have good : ∀ᶠ z in 𝓝 y,e.symm z∈w.source := ec.eventually (w.open_source.eventually_mem wx)
    have ru : f ∘ u=ᶠ[𝓝 y] id := by
      filter_upwards [e.open_target.eventually_mem hy,good] with z hz h
      change Y (w.symm (w (e.symm z)))=z
      rw [w.left_inv h,←ez,e.right_inv hz]
    have su : ContDiffAt ℝ ∞ u y := rest_mass_actual_continuous_true_local_inverse_germ f u id y J
      cs dJ uc contDiffAt_id ru
    have eq : e.symm=ᶠ[𝓝 y](w.symm ∘ u) := good.mono (fun z hz=>(w.left_inv hz).symm)
    exact ((wi.comp y (contMDiffAt_iff_contDiffAt.mpr su)).congr_of_eventuallyEq eq).contMDiffWithinAt

#print axioms actual_recovery_native_spatial_full_rank_jet_invertible
#print axioms actual_recovery_punctured_homeomorphism_from_regular_development_is_native_diffeomorphism
end
end EMClassification.Tod3.Recovery