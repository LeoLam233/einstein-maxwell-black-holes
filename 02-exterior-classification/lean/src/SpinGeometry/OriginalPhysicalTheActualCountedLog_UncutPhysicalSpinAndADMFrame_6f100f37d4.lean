import C30RSeatSpin.OriginalPhysicalTheLiteralFiniteLogRosterUsesItsActualADMAnnulusAndItsOwnLocalInnerSpinToProduceOneFullOriginalLiftR2
import C30RSeatSpin.OriginalPhysicalTheSameCountedCutLevelGetsItsNativeSpinFromItsOwnSmoothMaterialProductWithoutAnOldPhaseDerivativeR2

/-! The physical Spin and ADM frame on the original orbit space are
obtained from the finite native end roster itself. The separate smooth
parameter for an inner material cut, if its old stationary phase is
only continuous, is allowed only when it writes the same level set
of the same old counted end in the same underlying orbit space.
No smoothness of the old phase or global three-dimensional
triangulation is used. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)
local notation "ProdAngle" => ModelWithCorners.prod (𝓘(ℝ,ℝ)) Jℝ

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [ChartedSpace SpaceModel X] [IsManifold CutModel ∞ X] [SimplyConnectedSpace X]
variable {I : Type*} {W : I→Type*} [Finite I] [∀i,TopologicalSpace (W i)]

theorem the_actual_counted_finite_log_roster_with_the_same_true_adm_chart_and_its_genuine_smooth_material_cut_levels_produces_the_whole_original_spin_lift_and_uncut_adm_frame
    (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A)
    (fw : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source)
    (bw : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (E : ∀i,OpenPartialHomeomorph X (ℝ×W i))
    (a d b : I→ℝ)
    (tar : ∀i,(E i).target=Ioi (a i) ×ˢ (univ : Set (W i)))
    (ad : ∀i,a i≤d i) (db : ∀i,d i<b i)
    (closed : ∀i,∀h>d i,IsClosed {q|q∈(E i).source ∧ h≤(E i q).1})
    (sep : Pairwise (fun i j=>Disjoint (E i).source (E j).source))
    (compact : IsCompact (⋃i,originalNativeLogStrictDepth (E i) (b i))ᶜ)
    (outer : I) (ADMpoint : X)
    (af : ∀y : W outer,(E outer).symm (b outer,y)∈(A.chart ADMpoint).source)
    (wc : ∀i : {i : I // i≠outer},CompactSpace (W i.val))
    (ws : ∀i : {i : I // i≠outer},SimplyConnectedSpace (W i.val))
    (sphere : ∀i : {i : I // i≠outer},W i.val≃ₜactualTopologicalAngularStandardSphere)
    (origin : ∀i : {i : I // i≠outer},W i.val)
    (Z : {i : I // i≠outer}→Type*)
    [∀i,TopologicalSpace (Z i)] [∀i,T2Space (Z i)] [∀i,CompactSpace (Z i)]
    [∀i,ChartedSpace Ang (Z i)] [∀i,IsManifold Jℝ ∞ (Z i)]
    (F : ∀i,OpenPartialHomeomorph X (ℝ×Z i)) (r : {i : I // i≠outer}→ℝ)
    (inside : ∀i z,(r i,z)∈(F i).target)
    (ff : ∀i,ContMDiffOn CutModel ProdAngle ∞ (F i) (F i).source)
    (fb : ∀i,ContMDiffOn ProdAngle CutModel ∞ (F i).symm (F i).target)
    (same : ∀i,range (fun y : W i.val=>(E i.val).symm (b i.val,y))=
      range (fun z : Z i=>(F i).symm (r i,z)))
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p z,z∈(A.chart p).target → o.sign p z*o.sign p z=1)
    (sym : ∀p z,z∈(A.chart p).target→∀ v w,A.metric p z v w=A.metric p z w v)
    (pos : ∀p z,z∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    ∃ S : ActualC30RMarkedSpinLift A,
      (∀p z,S.coframe p z=actualPhysicalOrientedSpinCoframe (o.sign p z) (A.metric p z)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame S (A.chart ADMpoint)) := by
  let C (i : I) := originalPhysicalLogCollarOfNativeChart (E i) (tar i) (ad i) (closed i)
  have inner (i : I) (hi : i≠outer) :
      Nonempty (ActualOriginalLocalBoundarySpinFrames A o (actualOldAngularCutInclusion C b db i) (W i)) := by
    let j : {i : I // i≠outer} := ⟨i,hi⟩
    letI : CompactSpace (W i) := wc j
    letI : SimplyConnectedSpace (W i) := ws j
    let f := actualOldAngularCutInclusion C b db i
    have tarI (y : W i) : (b i,y)∈(E i).target := by
      rw [tar i]
      exact ⟨(ad i).trans_lt (db i),mem_univ _⟩
    have inj : Injective f := by
      intro y z same
      change (E i).symm (b i,y)=(E i).symm (b i,z) at same
      have p := congrArg (E i) same
      rw [(E i).right_inv (tarI y),(E i).right_inv (tarI z)] at p
      exact congrArg Prod.snd p
    exact an_original_counted_cut_and_its_own_smooth_material_reparametrization_of_the_identical_level_produce_the_actual_local_boundary_spin_for_the_old_marking
      A o fw bw f inj (sphere j) (origin j) (F j) (r j) (inside j) (ff j) (fb j) (same j) unit sym pos
  exact the_literal_actual_finite_log_roster_and_its_original_adm_cut_and_local_inner_angle_spin_give_the_whole_original_spin_and_uncut_frame
    E a d b tar ad db closed sep compact outer ADMpoint af inner connected unit sym pos diff

#print axioms the_actual_counted_finite_log_roster_with_the_same_true_adm_chart_and_its_genuine_smooth_material_cut_levels_produces_the_whole_original_spin_lift_and_uncut_adm_frame
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
