import TOD2_FORWARD_KN_ACTUAL_ANY_WHOLE_DEVELOPED_OPEN_DOMAIN_BECOMES_AN_ORIGINAL_SMOOTH_CHART_FROM_ITS_OWN_LOCAL_FULL_RANK_JETS_M25
namespace EMClassification.Tod3.Recovery
open Set Filter Function Topology SpinClifford Tod4 RestHarmonic
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem kn_actual_the_true_native_developing_full_rank_jets_give_the_required_local_homeomorphism_and_the_same_regular_normalized_jets_after_one_raw_mass_dilation
    {B:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
    (Y:B→SpaceModel) (c:SpaceModel) (l:ℝ) (ln:l≠0)
    (jet:∀x:B,∃w:OpenPartialHomeomorph B SpaceModel,x∈w.source ∧
      ContMDiffAt CutModel NativeSpaceModel ∞ w x ∧ ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (w x) ∧
      ContDiffAt ℝ ∞ (Y∘w.symm) (w x) ∧ IsUnit (actualNativeSpatialJacobian (Y∘w.symm) (w x)).det) :
    let Z:=fun x:B=>l • (Y x-c)
    IsLocalHomeomorph Y ∧ ∀x:B,∃w:OpenPartialHomeomorph B SpaceModel,x∈w.source ∧
      ContMDiffAt CutModel NativeSpaceModel ∞ w x ∧ ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (w x) ∧
      ContDiffAt ℝ ∞ (Z∘w.symm) (w x) ∧ IsUnit (actualNativeSpatialJacobian (Z∘w.symm) (w x)).det:=by
  intro Z
  constructor
  · apply IsLocalHomeomorph.mk
    intro x
    obtain ⟨w,hx,_,_,sm,de⟩:=jet x
    let f:=Y∘w.symm
    obtain ⟨J,dJ⟩:=actual_recovery_native_spatial_full_rank_jet_invertible f (w x) sm de
    let P:=sm.toOpenPartialHomeomorph f dJ (by simp)
    have hp:w x∈P.source:=sm.mem_toOpenPartialHomeomorph_source dJ (by simp)
    refine ⟨w.trans P,⟨hx,hp⟩,?_⟩
    intro y hy
    change Y y=Y (w.symm (w y))
    rw [w.left_inv hy.1]
  · intro x
    obtain ⟨w,hx,wf,wi,sm,de⟩:=jet x
    let f:=Y∘w.symm
    let z:=w x
    have sf:ContDiffAt ℝ ∞ f z:=sm
    have df:=sf.differentiableAt (by simp)
    have base:HasFDerivAt (fun y=>f y-c) (fderiv ℝ f z) z:=df.hasFDerivAt.sub_const c
    have dZ:HasFDerivAt (Z∘w.symm) (l • fderiv ℝ f z) z:=base.const_smul l
    have mat:actualNativeSpatialJacobian (Z∘w.symm) z=l • actualNativeSpatialJacobian f z:=by
      ext a b
      change actualSpatialTransferMatrix (fderiv ℝ (Z∘w.symm) z) a b=_
      rw [dZ.fderiv,actual_spatial_transfer_axis]
      change l*(fderiv ℝ f z (endUnitAxis b)) a=l*(actualSpatialTransferMatrix (fderiv ℝ f z) a b)
      rw [actual_spatial_transfer_axis]
    have cl:ContDiffAt ℝ ∞ (fun _:SpaceModel=>l) z:=contDiffAt_const
    have cc:ContDiffAt ℝ ∞ (fun _:SpaceModel=>c) z:=contDiffAt_const
    have reg:ContDiffAt ℝ ∞ (fun y:SpaceModel=>l • (f y-c)) z:=cl.smul (sf.sub cc)
    refine ⟨w,hx,wf,wi,reg,?_⟩
    rw [mat,Matrix.det_smul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ln) (isUnit_iff_ne_zero.mp de))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_native_developing_full_rank_jets_give_the_required_local_homeomorphism_and_the_same_regular_normalized_jets_after_one_raw_mass_dilation
