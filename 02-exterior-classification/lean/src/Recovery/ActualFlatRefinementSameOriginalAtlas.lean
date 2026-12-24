import integration_tod3.SpinActualPhysicalTransitionChain
import integration_tod3.RecoveryActualEuclideanPhysicalAtlasDevelopment

/-! The local Euclidean readings may belong to different physical spinors
and be performed in different original charts. The intervening Jacobian
is that of the SAME spatial metric atlas, not an added overlap orthogonality. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_recovery_native_jacobian_of_composition
    (f g : SpaceModel→SpaceModel) (y : SpaceModel)
    (df : DifferentiableAt ℝ f (g y)) (dg : DifferentiableAt ℝ g y) :
    actualNativeSpatialJacobian (f ∘ g) y=
      actualNativeSpatialJacobian f (g y)*actualNativeSpatialJacobian g y := by
  unfold actualNativeSpatialJacobian
  rw [(df.hasFDerivAt.comp y dg.hasFDerivAt).fderiv,actual_spatial_transfer_comp]

structure ActualTwoSidedPhysicalFlatRefinement {B : Type*} [TopologicalSpace B]
    (A : ActualSpatialMetricAtlas B) where
  K : B→OpenPartialHomeomorph SpaceModel SpaceModel
  center : ∀ i,A.chart i i∈(K i).source
  forward : ∀ i z,z∈(K i).source → ContDiffAt ℝ ∞ (K i) z ∧
    (actualNativeSpatialJacobian (K i) z).transpose*actualNativeSpatialJacobian (K i) z=A.metric i z
  inverse : ∀ i z,z∈(K i).target → ContDiffAt ℝ ∞ (K i).symm z ∧
    actualNativeSpatialMetricPull (A.metric i) (K i).symm z=1

variable {B : Type*} [TopologicalSpace B] {A : ActualSpatialMetricAtlas B}

def ActualTwoSidedPhysicalFlatRefinement.chart (H : ActualTwoSidedPhysicalFlatRefinement A) (i : B) :
    OpenPartialHomeomorph B SpaceModel := (A.chart i).trans (H.K i)

theorem ActualTwoSidedPhysicalFlatRefinement.actual_original_change_smooth_and_orthogonal
    (H : ActualTwoSidedPhysicalFlatRefinement A)
    (smooth : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source →
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x)) (p q x : B)
    (hp : x∈(H.chart p).source) (hq : x∈(H.chart q).source) :
    let f := (H.chart q) ∘ (H.chart p).symm
    let z := H.chart p x
    ContDiffAt ℝ ∞ f z ∧ (actualNativeSpatialJacobian f z).transpose*actualNativeSpatialJacobian f z=1 := by
  let K := H.K
  let T := A.transition p q
  let v := A.chart p x
  let w := A.chart q x
  let z := K p v
  let L := actualNativeSpatialJacobian (K q) w
  let M := actualNativeSpatialJacobian T v
  let R := actualNativeSpatialJacobian (K p).symm z
  have ap : x∈(A.chart p).source := hp.1
  have aq : x∈(A.chart q).source := hq.1
  have kp : v∈(K p).source := hp.2
  have kq : w∈(K q).source := hq.2
  have rt : (K p).symm z=v := (K p).left_inv kp
  have tv : T v=w := A.transition_reads ap
  have hj := H.forward q w kq
  have hi := H.inverse p z ((K p).map_source kp)
  have ht := smooth p q x ⟨ap,aq⟩
  have cf : ContDiffAt ℝ ∞ (K q) (T ((K p).symm z)) := by rw [rt,tv]; exact hj.1
  have ct : ContDiffAt ℝ ∞ T ((K p).symm z) := by rw [rt]; exact ht
  have ci : ContDiffAt ℝ ∞ (K p).symm z := hi.1
  let F := (K q) ∘ (T ∘ (K p).symm)
  change ContDiffAt ℝ ∞ F z ∧ (actualNativeSpatialJacobian F z).transpose*actualNativeSpatialJacobian F z=1
  refine ⟨cf.comp z (ct.comp z ci),?_⟩
  have full : actualNativeSpatialJacobian F z=L*(M*R) := by
    unfold F
    rw [actual_recovery_native_jacobian_of_composition (K q) (T ∘ (K p).symm) z (cf.differentiableAt (by simp))
      ((ct.comp z ci).differentiableAt (by simp)),
      actual_recovery_native_jacobian_of_composition T (K p).symm z (ct.differentiableAt (by simp)) (ci.differentiableAt (by simp))]
    change actualNativeSpatialJacobian (K q) (T ((K p).symm z))*
      (actualNativeSpatialJacobian T ((K p).symm z)*R)=L*(M*R)
    rw [rt,tv]
  have G : L.transpose*L=A.metric q w := hj.2
  have E : A.metric p v=M.transpose*A.metric q w*M := by
    have e := A.metricTransition p q x ⟨ap,aq⟩
    change A.metric p v=M.transpose*A.metric q (T v)*M at e
    rwa [tv] at e
  have Z : R.transpose*A.metric p v*R=1 := by
    have e := hi.2
    change R.transpose*A.metric p ((K p).symm z)*R=1 at e
    rwa [rt] at e
  rw [full]
  calc
    _=R.transpose*(M.transpose*(L.transpose*L)*M)*R := by simp only [Matrix.transpose_mul]; noncomm_ring
    _=1 := by rw [G,←E,Z]

theorem ActualTwoSidedPhysicalFlatRefinement.original_single_development
    [LocallyPathConnectedSpace B] [SimplyConnectedSpace B] (H : ActualTwoSidedPhysicalFlatRefinement A)
    (b : B) (smooth : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source →
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x)) :
    ∃ Y : B→SpaceModel,∀ i x,x∈(H.chart i).source →
      ∃ U : SpaceModel≃ₗᵢ[ℝ]SpaceModel,∃ c : SpaceModel,Y=ᶠ[𝓝 x](fun y=>U (H.chart i y)+c) := by
  apply actual_recovery_development_of_original_rigid_germs b H.chart (fun i=>⟨A.memSource i,H.center i⟩)
  intro i j x hi hj
  apply actual_recovery_rigid_transition_of_flat_original_overlap (H.chart i) (H.chart j) x hi hj
  · intro y h
    exact ((H.actual_original_change_smooth_and_orthogonal smooth j i y h.2 h.1).1).of_le (by simp)
  · intro y h
    exact (H.actual_original_change_smooth_and_orthogonal smooth j i y h.2 h.1).2

#print axioms actual_recovery_native_jacobian_of_composition
#print axioms ActualTwoSidedPhysicalFlatRefinement.actual_original_change_smooth_and_orthogonal
#print axioms ActualTwoSidedPhysicalFlatRefinement.original_single_development
end
end EMClassification.Tod3.Recovery
