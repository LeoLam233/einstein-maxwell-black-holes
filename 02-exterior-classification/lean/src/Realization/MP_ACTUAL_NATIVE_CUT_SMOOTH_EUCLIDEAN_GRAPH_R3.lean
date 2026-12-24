import TOD2_REALIZATION_MP_ACTUAL_NATIVE_CUT_ONE_PHYSICAL_CARTESIAN_GRAPH_R2
import TOD2_REALIZATION_ACTUAL_WROTE_TANGENT_BY_TRUE_SHORT_CURVE_R4

/-! The same puncture graph is a smooth immersion in its true
Euclidean spatial labels; the spatial projection is its smooth
left inverse and supplies the actual derivative injection. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

def mpActualEuclideanCutOpen (P:MPCenters k) : Opens SpaceModel :=
  ⟨{x|∀i,x≠mpOriginalFullSpatialCLE (P.center i)},by
    have eqDom : {x:SpaceModel|∀i,x≠mpOriginalFullSpatialCLE (P.center i)}=(range (mpOriginalFullSpatialCLE∘P.center))ᶜ:=by
      ext x
      simp only [mem_ofPred_eq,mem_compl_iff,mem_range,not_exists,Function.comp_apply]
      exact forall_congr' (fun i=>not_congr eq_comm)
    rw [eqDom]
    exact (Set.finite_range (mpOriginalFullSpatialCLE∘P.center)).isClosed.isOpen_compl⟩

def mpActualEuclideanCutSourceEquivalence (P:MPCenters k) :
    P.Exterior≃ₜP.mpActualEuclideanCutOpen :=
  P.mpOriginalExteriorSameSpatialPuncturesHomeomorph

def mpActualEuclideanAssembleSpatialCL : SpaceModel→L[ℝ]E :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun x=>∑i:Ix3,x i • eAxis i.succ
    map_add':=fun x y=>by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul':=fun a x=>by simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }

theorem mp_actual_Euclidean_assemble_same_spatial_rows (x:SpaceModel) :
    mpActualEuclideanAssembleSpatialCL x=actualMPAssembleCartesian (0,WithLp.ofLp x) := by
  change (∑i:Ix3,x i • eAxis i.succ)=0 • eAxis 0+∑i:Ix3,x i • eAxis i.succ
  simp only [zero_smul,zero_add]

theorem OriginalMPFiniteCutData.nativeCutEuclideanGraph_is_smooth_immersed_and_same_level
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B) (τ:ℝ) :
    let _S:=P.mpActualEuclideanCutOpen
    let e:=P.mpActualEuclideanCutSourceEquivalence
    let j:=D.nativeCutGraphOnSameSpatial P B τ∘e.symm
    ContMDiff CutModel STModel ∞ j∧
    (∀x,Injective (mfderiv CutModel STModel j x))∧
    IsEmbedding j∧range j={x|D.nativeClock P B x=τ} := by
  intro S e j
  let A:=P.mpActualOriginalNativeCartesianStationaryProduct
  let ι₀:=fun x:S=>A (0,e.symm x)
  let q:=fun x:P.actualMPExteriorOpen=>e (A.symm x).2
  have j₀ : ContMDiff CutModel STModel ∞ ι₀ := by
    apply (ContMDiff.subtypeVal_comp_iff P.actualMPExteriorOpen ι₀).mp
    have E₀ : Subtype.val ∘ ι₀=(mpActualEuclideanAssembleSpatialCL:SpaceModel→E) ∘ Subtype.val := by
      funext x
      change actualMPAssembleCartesian (0,WithLp.ofLp x.val)=mpActualEuclideanAssembleSpatialCL x.val
      exact (mp_actual_Euclidean_assemble_same_spatial_rows x.val).symm
    rw [E₀]
    exact mpActualEuclideanAssembleSpatialCL.contDiff.contMDiff.comp
      (contMDiff_subtype_val (I:=CutModel) (U:=S))
  have H : ContMDiff CutModel RModel ∞ (fun x:S=>τ-D.nativeClock P B (ι₀ x)):=
    contMDiff_const.sub ((D.nativeClock_smooth P B).comp j₀)
  have Jform : j=fun x:S=>P.mpActualNativeCartesianTimeTranslation
      (τ-D.nativeClock P B (ι₀ x)) (ι₀ x) := by
    funext x
    have E₀:=P.mp_actual_original_native_product_true_time_action (τ-D.nativeClock P B (ι₀ x)) (0,e.symm x)
    change j x=P.mpActualNativeCartesianTimeTranslation (τ-D.nativeClock P B (ι₀ x)) (A (0,e.symm x))
    rw [E₀,add_zero]
    rfl
  have J : ContMDiff CutModel STModel ∞ j :=
    Jform.symm ▸ (P.mp_actual_original_Cartesian_time_shift_is_jointly_smooth.comp (H.prodMk j₀))
  have Q : ContMDiff STModel CutModel ∞ q := by
    apply (ContMDiff.subtypeVal_comp_iff S q).mp
    have R₀ : Subtype.val ∘ q=(mpOriginalFullSpatialCLE:Spatial→SpaceModel)∘
        (normMPNativeSpatialProjection:SpaceTimeModel→Spatial)∘Subtype.val:=rfl
    rw [R₀]
    exact mpOriginalFullSpatialCLE.contDiff.contMDiff.comp
      (normMPNativeSpatialProjection.contDiff.contMDiff.comp
        (contMDiff_subtype_val (I:=STModel) (U:=P.actualMPExteriorOpen)))
  obtain ⟨emb,R,L⟩:=D.nativeCutGraph_is_embedding_and_exact_level P B τ
  have Li : LeftInverse q j := fun x=>(congrArg e (L (e.symm x))).trans (e.apply_symm_apply x)
  refine ⟨J,?_,emb.comp e.symm.isEmbedding,?_⟩
  · intro x a b h
    have dJ : MDifferentiableAt CutModel STModel j x:=J.contMDiffAt.mdifferentiableAt (by simp)
    have dQ : MDifferentiableAt STModel CutModel q (j x):=Q.contMDiffAt.mdifferentiableAt (by simp)
    have Lc : q ∘ j=id:=Li.comp_eq_id
    have C (u:TangentSpace CutModel x) :
        (show SpaceModel from mfderiv STModel CutModel q (j x) (mfderiv CutModel STModel j x u))=u := by
      have A := mfderiv_comp_apply x dQ dJ u
      rw [Lc,mfderiv_id] at A
      exact A.symm
    exact (C a).symm.trans ((congrArg (fun z:E=>(show SpaceModel from mfderiv STModel CutModel q (j x) z)) h).trans (C b))
  · apply Subset.antisymm
    · exact fun y ⟨x,X⟩=>R ▸ ⟨e.symm x,X⟩
    · intro y H₀
      obtain ⟨x,X⟩ := (show y∈range (D.nativeCutGraphOnSameSpatial P B τ) from R.symm ▸ H₀)
      exact ⟨e x,(congrArg (D.nativeCutGraphOnSameSpatial P B τ) (e.symm_apply_apply x)).trans X⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_Euclidean_assemble_same_spatial_rows
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.nativeCutEuclideanGraph_is_smooth_immersed_and_same_level
