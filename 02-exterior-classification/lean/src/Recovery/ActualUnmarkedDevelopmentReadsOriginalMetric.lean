import integration_tod3.RecoveryActualFlatRefinementSameOriginalAtlas
import Mathlib.Topology.IsLocalHomeomorph

/-! The singly-developed points give a genuine local homeomorphism, smooth
with the specified physical Gram in EVERY original chart, not only in
the preselected subordinate Euclidean readings. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

def actualRecoveryAffineOrthogonalHomeomorph (U : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (b : SpaceModel) :
    SpaceModel≃ₜSpaceModel where
  toFun := fun v=>U v+b
  invFun := fun z=>U.symm (z-b)
  left_inv := fun v=>by simp
  right_inv := fun z=>by simp
  continuous_toFun := U.continuous.add continuous_const
  continuous_invFun := U.symm.continuous.comp (continuous_id.sub continuous_const)

theorem actual_recovery_linear_isometry_Gram_on_the_axes
    (U : SpaceModel≃ₗᵢ[ℝ]SpaceModel) :
    let L := U.toContinuousLinearEquiv.toContinuousLinearMap
    (actualSpatialTransferMatrix L).transpose*actualSpatialTransferMatrix L=1 := by
  dsimp only
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,actual_spatial_transfer_axis]
  calc
    _=inner ℝ (U (endUnitAxis j)) (U (endUnitAxis i)) := by rw [PiLp.inner_apply]; rfl
    _=inner ℝ (endUnitAxis j) (endUnitAxis i) := U.inner_map_map _ _
    _=(1:SpinRealMatrix) i j := by
      rw [endUnitAxis_basis j,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
      simp [endUnitAxis,Matrix.one_apply]

theorem actual_recovery_affine_chart_germs_give_original_local_homeomorph
    {B : Type*} [TopologicalSpace B] (K : B→OpenPartialHomeomorph B SpaceModel)
    (inside : ∀ x,x∈(K x).source) (Y : B→SpaceModel)
    (germ : ∀ x,∃ U : SpaceModel≃ₗᵢ[ℝ]SpaceModel,∃ c : SpaceModel,
      Y=ᶠ[𝓝 x](fun y=>U (K x y)+c)) : IsLocalHomeomorph Y := by
  apply IsLocalHomeomorph.mk
  intro x
  obtain ⟨U,c,r⟩ := germ x
  obtain ⟨V,sub,Vo,xV⟩ := mem_nhds_iff.mp r
  let T := actualRecoveryAffineOrthogonalHomeomorph U c
  let E := ((K x).trans T.toOpenPartialHomeomorph).restrOpen V Vo
  exact ⟨E,⟨⟨inside x,Set.mem_univ _⟩,xV⟩,fun y hy=>sub hy.2⟩

variable {B : Type*} [TopologicalSpace B] {A : ActualSpatialMetricAtlas B}

theorem ActualTwoSidedPhysicalFlatRefinement.original_metric_in_every_chart
    (H : ActualTwoSidedPhysicalFlatRefinement A)
    (smooth : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source →
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x))
    (Y : B→SpaceModel)
    (germ : ∀ x,∃ U : SpaceModel≃ₗᵢ[ℝ]SpaceModel,∃ c : SpaceModel,
      Y=ᶠ[𝓝 x](fun y=>U (H.chart x y)+c)) (p x : B) (hx : x∈(A.chart p).source) :
    let z := A.chart p x
    let F := Y ∘ (A.chart p).symm
    ContDiffAt ℝ ∞ F z ∧ (actualNativeSpatialJacobian F z).transpose*actualNativeSpatialJacobian F z=A.metric p z := by
  let e := A.chart p
  let z := e x
  let w := A.chart x x
  let T := A.transition p x
  let k := H.K x
  let M := actualNativeSpatialJacobian T z
  let P := actualNativeSpatialJacobian k w
  obtain ⟨U,c,g⟩ := germ x
  let L := U.toContinuousLinearEquiv.toContinuousLinearMap
  let N := actualSpatialTransferMatrix L
  let Aff : SpaceModel→SpaceModel := fun v=>U v+c
  have Ts : ContDiffAt ℝ ∞ T z := smooth p x x ⟨hx,A.memSource x⟩
  have Tw : T z=w := A.transition_reads hx
  have fwd := H.forward x w (H.center x)
  have ks : ContDiffAt ℝ ∞ k (T z) := Tw.symm ▸ fwd.1
  have aS : ContDiff ℝ ∞ Aff := L.contDiff.add contDiff_const
  have xy : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have C := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hx))
    change Tendsto e.symm (𝓝 z) (𝓝 (e.symm (e x))) at C
    rwa [e.left_inv hx] at C
  have same : Y ∘ e.symm=ᶠ[𝓝 z](Aff ∘ (k ∘ T)) := g.comp_tendsto xy
  have j : actualNativeSpatialJacobian (Y ∘ e.symm) z=N*(P*M) := by
    have ed : actualNativeSpatialJacobian (Y ∘ e.symm) z=actualNativeSpatialJacobian (Aff ∘ (k ∘ T)) z :=
      congrArg actualSpatialTransferMatrix (same.fderiv_eq (𝕜:=ℝ))
    rw [ed,actual_recovery_native_jacobian_of_composition Aff (k ∘ T) z (aS.differentiable (by simp) _)
      ((ks.comp z Ts).differentiableAt (by simp)),
      actual_recovery_native_jacobian_of_composition k T z (ks.differentiableAt (by simp)) (Ts.differentiableAt (by simp)),Tw]
    have lin (y : SpaceModel) : actualNativeSpatialJacobian Aff y=N := by
      exact congrArg actualSpatialTransferMatrix ((L.hasFDerivAt.add_const c).fderiv)
    rw [lin]
  have G : P.transpose*P=A.metric x w := fwd.2
  have O : N.transpose*N=1 := actual_recovery_linear_isometry_Gram_on_the_axes U
  have E : A.metric p z=M.transpose*A.metric x w*M := by
    have a := A.metricTransition p x x ⟨hx,A.memSource x⟩
    change A.metric p z=M.transpose*A.metric x (T z)*M at a
    rwa [Tw] at a
  refine ⟨(aS.contDiffAt.comp z (ks.comp z Ts)).congr_of_eventuallyEq same,?_⟩
  change (actualNativeSpatialJacobian (Y ∘ e.symm) z).transpose*actualNativeSpatialJacobian (Y ∘ e.symm) z=A.metric p z
  rw [j]
  calc
    _=M.transpose*(P.transpose*(N.transpose*N)*P)*M := by simp only [Matrix.transpose_mul]; noncomm_ring
    _=_ := by rw [O,mul_one,G,←E]

theorem ActualTwoSidedPhysicalFlatRefinement.single_actual_developing_local_isometry
    [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
    (H : ActualTwoSidedPhysicalFlatRefinement A) (b : B)
    (smooth : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source →
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x)) :
    ∃ Y : B→SpaceModel,IsLocalHomeomorph Y ∧ ∀ p z,z∈(A.chart p).target →
      ContDiffAt ℝ ∞ (Y ∘ (A.chart p).symm) z ∧
        (actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) z).transpose*
          actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) z=A.metric p z := by
  obtain ⟨Y,G⟩ := H.original_single_development b smooth
  have ins (x : B) : x∈(H.chart x).source := ⟨A.memSource x,H.center x⟩
  have germ (x : B) := G x x (ins x)
  refine ⟨Y,actual_recovery_affine_chart_germs_give_original_local_homeomorph H.chart ins Y germ,?_⟩
  intro p z hz
  have row := H.original_metric_in_every_chart smooth Y germ p ((A.chart p).symm z) ((A.chart p).map_target hz)
  dsimp only at row
  rwa [(A.chart p).right_inv hz] at row

#print axioms actual_recovery_linear_isometry_Gram_on_the_axes
#print axioms actual_recovery_affine_chart_germs_give_original_local_homeomorph
#print axioms ActualTwoSidedPhysicalFlatRefinement.original_metric_in_every_chart
#print axioms ActualTwoSidedPhysicalFlatRefinement.single_actual_developing_local_isometry
end
end EMClassification.Tod3.Recovery
