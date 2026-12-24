import C30RSeatSpin.OriginalPhysicalTheTwoIdenticalRealSpacetimeWritersProduceTheirOwnFullMetricCompatibleTransitionAndMeasuredGraphReader

/-! A physical finite-meridian estimate tests all unit normals to
its actual material graph. The native unit normal of the very same
graph qualifies by differentiating the true overlap, even if no
inverse of the spatial reparametrization has been constructed.
All its pairings remain in the original spacetime at one event. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]

theorem c30rTod2_the_same_true_spacetime_graph_germ_puts_every_native_unit_normal_in_the_original_material_lapse_test_without_a_spatial_inverse
    (B : MetricField M) (T : ∀ p : M,TVec p)
    (X Y : SpaceTimeModel→M) (F : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (g : R→SpaceTimeModel) (k : SpaceModel→SpaceTimeModel) (q : R→SpaceModel)
    (U : Set R) (Oo : IsOpen U) (x : R) (xu : x∈U)
    (same : EqOn (X∘F∘g) (Y∘k∘q) U)
    (Xc : MDifferentiableAt STModel STModel X (F (g x)))
    (Yc : MDifferentiableAt STModel STModel Y (k (q x)))
    (gc : DifferentiableAt ℝ g x) (kc : DifferentiableAt ℝ k (q x)) (qc : DifferentiableAt ℝ q x)
    (η : ℝ) :
    let m := X (F (g x))
    let m' := Y (k (q x))
    let J := (mfderiv STModel STModel X (F (g x))).comp F
    let K := mfderiv STModel STModel Y (k (q x))
    (∀ n : TVec m,B m n n= -1→(∀ v : R,B m n (J (fderiv ℝ g x v))=0)→|-B m n (T m)|<η) →
    ∀ n : TVec m',B m' n n= -1→(∀ v : SpaceModel,B m' n (K (fderiv ℝ k (q x) v))=0)→
      |-B m' n (T m')|<η := by
  intro m m' J K price n un orth
  let A := 𝓘(ℝ,R)
  let Z := X∘F∘g
  let W := Y∘k∘q
  have fg : HasFDerivAt (F∘g) (F.comp (fderiv ℝ g x)) x :=
    F.hasFDerivAt.comp x gc.hasFDerivAt
  have kq : HasFDerivAt (k∘q) ((fderiv ℝ k (q x)).comp (fderiv ℝ q x)) x :=
    kc.hasFDerivAt.comp x qc.hasFDerivAt
  let dZ : R →L[ℝ] SpaceTimeModel := mfderiv A STModel Z x
  let dW : R →L[ℝ] SpaceTimeModel := mfderiv A STModel W x
  have a (v : R) : dZ v=J (fderiv ℝ g x v) := by
    have Hr := mfderiv_comp_apply (I:=A) (I':=STModel) (I'':=STModel) x Xc fg.hasMFDerivAt.mdifferentiableAt v
    rw [fg.hasMFDerivAt.mfderiv] at Hr
    exact Hr
  have b (v : R) : dW v=K (fderiv ℝ k (q x) (fderiv ℝ q x v)) := by
    have Hr := mfderiv_comp_apply (I:=A) (I':=STModel) (I'':=STModel) x Yc kq.hasMFDerivAt.mdifferentiableAt v
    rw [kq.hasMFDerivAt.mfderiv] at Hr
    exact Hr
  have common : Z=ᶠ[𝓝 x] W := (Oo.eventually_mem xu).mono (fun _ z=>same z)
  have event : Z x = W x := common.self_of_nhds
  have dSame : dZ=dW := by
    have eq := common.mfderiv_eq (I:=A) (I':=STModel)
    have eq' : dZ = (ContinuousLinearMap.id ℝ SpaceTimeModel).comp dW := eq
    simpa only [ContinuousLinearMap.id_comp] using eq'
  let pair : M→SpaceTimeModel→SpaceTimeModel→ℝ := fun p d e=>B p d e
  let lapse : M→SpaceTimeModel→ℝ := fun p d=> -B p d (T p)
  have un' : pair (Z x) n n= -1 := by
    rw [event]
    exact un
  have orth' (v : R) : pair (Z x) n (J (fderiv ℝ g x v))=0 := by
    rw [event,←a v,dSame,b v]
    exact orth (fderiv ℝ q x v)
  have bound : |lapse (Z x) n|<η := price n un' orth'
  rw [event] at bound
  exact bound

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_true_spacetime_graph_germ_puts_every_native_unit_normal_in_the_original_material_lapse_test_without_a_spatial_inverse