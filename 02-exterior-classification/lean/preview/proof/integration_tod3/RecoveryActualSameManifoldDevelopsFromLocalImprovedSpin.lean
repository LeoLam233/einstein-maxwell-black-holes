import integration_tod3.RecoveryActualUnmarkedDevelopmentReadsOriginalMetric
import integration_tod3.RecoveryActualPhysicalConformalAtlasFromSameScalar
import integration_tod3.RecoveryActualFlatPatchFromOriginalImprovedSpinGerm

/-! Static §9: the finite-core §8 limits need only be nonzero in one
available physical spin chart at each point. The limits need not be
aligned between different cores. The result is a single actual smooth
local isometry from the original simply connected manifold, reading the
original conformal metric in every registered chart, including the end. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {B : Type*} [TopologicalSpace B]

structure ActualLocalImprovedLimitAtPoint (A : ActualSpatialMetricAtlas B) (u : B→ℝ) (x : B) where
  index : B
  contains : x∈(A.chart index).source
  domain : Set SpaceModel
  open_domain : IsOpen domain
  in_target : domain⊆(A.chart index).target
  center : A.chart index x∈domain
  spin : SpaceModel→Spin
  smooth : ∀ a,ContDiffOn ℝ ∞ (fun y=>spin y a) domain
  center_positive : 0<sqSpin (spin (A.chart index x))
  improved : ∀ y∈domain,∀ i,
    actualNativeSpinImprovedCov (A.metric index) (u ∘ (A.chart index).symm) i spin y=0

theorem actual_recovery_same_local_isometry_in_another_original_chart
    (A : ActualSpatialMetricAtlas B) (Y : B→SpaceModel) (p q x : B)
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (smooth : ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x))
    (sq : ContDiffAt ℝ ∞ (Y ∘ (A.chart q).symm) (A.chart q x))
    (gq : (actualNativeSpatialJacobian (Y ∘ (A.chart q).symm) (A.chart q x)).transpose*
      actualNativeSpatialJacobian (Y ∘ (A.chart q).symm) (A.chart q x)=A.metric q (A.chart q x)) :
    let z := A.chart p x
    let F := Y ∘ (A.chart p).symm
    ContDiffAt ℝ ∞ F z ∧ (actualNativeSpatialJacobian F z).transpose*actualNativeSpatialJacobian F z=A.metric p z := by
  let e := A.chart p
  let z := e x
  let T := A.transition p q
  let G := Y ∘ (A.chart q).symm
  let w := A.chart q x
  let N := actualNativeSpatialJacobian G w
  let M := actualNativeSpatialJacobian T z
  have tw : T z=w := A.transition_reads hp
  have cont : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have D := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hp))
    change Tendsto e.symm (𝓝 z) (𝓝 (e.symm (e x))) at D
    rwa [e.left_inv hp] at D
  have same : Y ∘ e.symm=ᶠ[𝓝 z](G ∘ T) :=
    (cont.eventually ((A.chart q).open_source.mem_nhds hq)).mono (fun y hy=>by
      change Y (e.symm y)=Y ((A.chart q).symm (A.chart q (e.symm y)))
      rw [(A.chart q).left_inv hy])
  have sg : ContDiffAt ℝ ∞ G (T z) := tw.symm ▸ sq
  have J : actualNativeSpatialJacobian (Y ∘ e.symm) z=N*M := by
    have E := congrArg actualSpatialTransferMatrix (same.fderiv_eq (𝕜:=ℝ))
    change actualNativeSpatialJacobian (Y ∘ e.symm) z=actualNativeSpatialJacobian (G ∘ T) z at E
    rw [E,actual_recovery_native_jacobian_of_composition G T z (sg.differentiableAt (by simp))
      (smooth.differentiableAt (by simp)),tw]
  have AJ := A.metricTransition p q x ⟨hp,hq⟩
  change A.metric p z=M.transpose*A.metric q (T z)*M at AJ
  rw [tw] at AJ
  refine ⟨(sg.comp z smooth).congr_of_eventuallyEq same,?_⟩
  change (actualNativeSpatialJacobian (Y ∘ e.symm) z).transpose*actualNativeSpatialJacobian (Y ∘ e.symm) z=A.metric p z
  rw [J]
  calc
    _=M.transpose*(N.transpose*N)*M := by rw [Matrix.transpose_mul]; noncomm_ring
    _=_ := by rw [gq,←AJ]

theorem actual_recovery_one_original_development_from_local_improved_limits
    [LocallyPathConnectedSpace B] [SimplyConnectedSpace B] (A : ActualSpatialMetricAtlas B) (u : B→ℝ)
    (U : ∀ p,ContDiffOn ℝ ∞ (u ∘ (A.chart p).symm) (A.chart p).target)
    (smooth : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source →
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x))
    (sy : ∀ p y,y∈(A.chart p).target → ∀ a b,A.metric p y a b=A.metric p y b a)
    (po : ∀ p y,y∈(A.chart p).target → ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (patch : ∀ x,Nonempty (ActualLocalImprovedLimitAtPoint A u x)) (b : B) :
    ∃ Y : B→SpaceModel,IsLocalHomeomorph Y ∧ ∀ p z,z∈(A.chart p).target →
      ContDiffAt ℝ ∞ (Y ∘ (A.chart p).symm) z ∧
        (actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) z).transpose*
        actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) z=
          (Real.exp (u ((A.chart p).symm z)))^2 • A.metric p z := by
  classical
  let D := fun x=>Classical.choice (patch x)
  let σ := fun x=>(D x).index
  let R := actualRecoveryReindexOriginalMetricAtlas A σ (fun x=>(D x).contains)
  let RU (p : B) : ContDiffOn ℝ ∞ (u ∘ (R.chart p).symm) (R.chart p).target := U (σ p)
  let C := actualRecoveryPhysicalConformalAtlas R u RU
  let C₀ := actualRecoveryPhysicalConformalAtlas A u U
  have localCoord (x : B) : ∃ L : OpenPartialHomeomorph SpaceModel SpaceModel,C.chart x x∈L.source ∧
      (∀ z∈L.source,ContDiffAt ℝ ∞ L z ∧
        (actualNativeSpatialJacobian L z).transpose*actualNativeSpatialJacobian L z=C.metric x z) ∧
      (∀ z∈L.target,ContDiffAt ℝ ∞ L.symm z ∧ actualNativeSpatialMetricPull (C.metric x) L.symm z=1) := by
    let d := D x
    obtain ⟨L,c,_,fw,iv⟩ := actual_recovery_local_flat_coordinates_from_same_improved_limit_at_center
      d.domain d.open_domain (A.metric d.index) (u ∘ (A.chart d.index).symm) d.spin
      (fun a b=>(A.metricSmooth d.index a b).mono d.in_target) ((U d.index).mono d.in_target)
      (fun y hy=>sy d.index y (d.in_target hy)) (fun y hy=>po d.index y (d.in_target hy))
      d.smooth d.improved _ d.center d.center_positive
    exact ⟨L,c,fw,iv⟩
  choose L ctr fw iv using localCoord
  let H : ActualTwoSidedPhysicalFlatRefinement C := ⟨L,ctr,fw,iv⟩
  obtain ⟨Y,loc,all⟩ := H.single_actual_developing_local_isometry b
    (fun p q x hx=>smooth (σ p) (σ q) x hx)
  refine ⟨Y,loc,?_⟩
  intro p z hz
  let x := (A.chart p).symm z
  have hp : x∈(A.chart p).source := (A.chart p).map_target hz
  have hq : x∈(A.chart (σ x)).source := (D x).contains
  have s := all x (A.chart (σ x) x) ((A.chart (σ x)).map_source hq)
  have row := actual_recovery_same_local_isometry_in_another_original_chart C₀ Y p (σ x) x hp hq
    (smooth p (σ x) x ⟨hp,hq⟩) s.1 s.2
  have eq : A.chart p x=z := (A.chart p).right_inv hz
  change ContDiffAt ℝ ∞ (Y ∘ (A.chart p).symm) (A.chart p x) ∧
    (actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) (A.chart p x)).transpose*
      actualNativeSpatialJacobian (Y ∘ (A.chart p).symm) (A.chart p x)=C₀.metric p (A.chart p x) at row
  rw [eq] at row
  exact row

#print axioms actual_recovery_same_local_isometry_in_another_original_chart
#print axioms actual_recovery_one_original_development_from_local_improved_limits
end
end EMClassification.Tod3.Recovery
