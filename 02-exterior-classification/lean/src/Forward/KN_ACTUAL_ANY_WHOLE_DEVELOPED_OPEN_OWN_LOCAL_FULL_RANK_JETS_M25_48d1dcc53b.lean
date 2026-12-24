import integration_tod3.RecoveryActualPuncturedDevelopmentGetsNativeSmoothMarking
import integration_tod3.RecoveryActualCylindersAllPunctures
import integration_tod3.RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin
import integration_tod3.RestActualOriginalTailActualInverseGerm

/-! The same proof of native invertibility works for any open range established from a genuine developing map. No inverse differential is assumed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Topology SpinClifford Tod4 RestHarmonic
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

theorem kn_actual_genuine_whole_open_development_gets_a_native_full_diffeomorphism_from_its_orbit_jets
    (Ω : Set SpaceModel) (op : IsOpen Ω) (b : B) (Y : B→SpaceModel) (F : B≃ₜΩ) (read : ∀x,(F x).val=Y x)
    (native : ∀x:B,∃ w : OpenPartialHomeomorph B SpaceModel,x∈w.source ∧
      ContMDiffAt CutModel NativeSpaceModel ∞ w x ∧ ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (w x) ∧
      ContDiffAt ℝ ∞ (Y ∘ w.symm) (w x) ∧ IsUnit (actualNativeSpatialJacobian (Y ∘ w.symm) (w x)).det) :
    ∃ e : OpenPartialHomeomorph B SpaceModel,e.source=univ ∧ e.target=Ω ∧
      (∀x,e x=Y x) ∧ ContMDiffOn CutModel NativeSpaceModel ∞ e e.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target := by
  let _ : Nonempty B := ⟨b⟩
  let U : Set SpaceModel := Ω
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

#print axioms kn_actual_genuine_whole_open_development_gets_a_native_full_diffeomorphism_from_its_orbit_jets
end
end EMClassification.Tod3.Recovery