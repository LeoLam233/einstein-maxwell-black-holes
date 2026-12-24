import TOD4_TOD5_S1_ACTUAL_EQUAL_NATIVE_EXTERIOR_GERMS_HAVE_THE_SAME_STRICT_REAL_INWARD_CONE_R4
import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR
import TOD4_S1_ACTUAL_CUTOFF_OF_ONE_TRUE_PHYSICAL_CONSTANT_OBSERVER_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2800000 in
/-- A true inward native column in a source chart remains
strictly inward for every incident genuine receiver constraint.
The two rooms read the same actual separated label germ, and
the vector is transported by its physical tangent differential.
Thus independently named incident faces need not be identified. -/
theorem ClassificationInput.actualS1_native_inward_column_remains_strict_in_any_room_of_the_same_original_label
    (H : ClassificationInput (M:=M) (S:=S)) {I J : Type*} [Finite I] [Finite J]
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (p q : M)
    (f : I→SpaceTimeModel→ℝ) (g : J→SpaceTimeModel→ℝ) (v : SpaceTimeModel) :
    let x := l.point
    let e := extChartAt STModel p
    let u := extChartAt STModel q
    let z := e x
    let y := u x
    x∈e.source→x∈u.source→
    l.germ=𝓝[{a|∀ i,0<f i (e a)}] x→l.germ=𝓝[{a|∀ j,0<g j (u a)}] x→
    (∀ i,0≤f i z)→(∀ i,DifferentiableAt ℝ (f i) z)→(∀ j,DifferentiableAt ℝ (g j) y)→
    (∀ j,g j y=0→fderiv ℝ (g j) y≠0)→
    (∀ i,f i z=0→0<fderiv ℝ (f i) z v)→
    ∀ j,g j y=0→0<fderiv ℝ (g j) y (chartForward q x (chartBackward p x v)) := by
  intro x e u z y X Y F G f0 fD gD gNZ inward
  let R := H.rechart p q
  let w := fun j=>g j∘R
  let T := fderiv ℝ R z
  have Rz : R z=y := H.rechart_val X q
  have rS : ContDiffAt ℝ ∞ R z := H.actual_rechart_smooth_on_original_overlap p q
    (e.map_source X) (by rwa [e.left_inv X])
  have rD := rS.differentiableAt (by simp)
  have tr (a : SpaceTimeModel) : T a=chartForward q x (chartBackward p x a) := by
    have D := H.rechart_deriv X Y (chartBackward p x a)
    change T (chartForward p x (chartBackward p x a))=_
      at D
    rw [chartForward_backward p x X] at D
    exact D
  have Ts : Surjective T := by
    intro a
    refine ⟨chartForward p x (chartBackward q x a),?_⟩
    rw [tr,chartBackward_forward p x X,chartForward_backward q x Y]
  have D (j : J) : HasFDerivAt (w j) ((fderiv ℝ (g j) y).comp T) z := by
    have M := (show DifferentiableAt ℝ (g j) (R z) from Rz.symm ▸ gD j).hasFDerivAt.comp z rD.hasFDerivAt
    rw [Rz] at M
    exact M
  have wNZ (j : J) (Z : w j z=0) : fderiv ℝ (w j) z≠0 := by
    have G : g j y=0 := by
      change g j (R z)=0 at Z
      rwa [Rz] at Z
    intro E
    apply gNZ j G
    apply ContinuousLinearMap.ext
    intro a
    obtain ⟨b,B⟩ := Ts a
    have Z := congrArg (fun F : SpaceTimeModel→L[ℝ]ℝ=>F b) ((D j).fderiv.symm.trans E)
    change fderiv ℝ (g j) y (T b)=0 at Z
    rwa [B] at Z
  have ambient : ∀ᶠ a in 𝓝 x,(∀ i,0<f i (e a))↔∀ j,0<g j (u a) := by
    have K := nhdsWithin_eq_iff_eventuallyEqSet.mp (F.symm.trans G)
    exact K.mono (fun _ E=>Iff.of_eq E)
  have invC : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have E := ((continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds (e.map_source X))).tendsto
    change Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) at E
    rwa [e.left_inv X] at E
  have read : ∀ᶠ a in 𝓝 z,(∀ i,0<f i a)↔∀ j,0<w j a := by
    filter_upwards [invC.eventually ambient,(isOpen_extChartAt_target p).eventually_mem (e.map_source X)] with a A B
    have E := H.rechart_val (e.map_target B) q
    change R (e (e.symm a))=u (e.symm a) at E
    rw [e.right_inv B] at E
    rw [e.right_inv B,←E] at A
    exact A
  have got := actualS1_same_signed_exterior_germ_transfers_strict_inward_vectors
    f w z v f0 fD (fun j=>(D j).differentiableAt) wNZ read inward
  intro j Z
  have out := got j (show w j z=0 from by change g j (R z)=0; rwa [Rz])
  rw [(D j).fderiv] at out
  change 0<fderiv ℝ (g j) y (T v) at out
  rwa [tr] at out

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_native_inward_column_remains_strict_in_any_room_of_the_same_original_label
