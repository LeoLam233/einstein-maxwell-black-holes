import integration_tod3.SpinActualOnlyTheOldPhysicalChartOnEachCappedOverlapProducesTheOriginalSmoothSpinPrelift
import integration_tod3.SpinActualTheCoherentSmoothQuaternionAtEveryTrueStarGivesARealFrameAndFibreCoordinatesOnTheWholeUncutOriginalTail

/-! Near one filled endpoint the finite subordinate closed stars all
use the same old polar room. For the distinguished end choose that
old room to be the literal physical ADM Cartesian parameter. Its
reference rotation to every competing little star is then the
identity. The true spherical sign-cover trivialization constructs
one frame on the entire uncut old end, without assuming any of its
intersections with stars is simply connected. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8200000

variable {B J I P : Type*} [TopologicalSpace B] [Fintype J]

omit [Fintype J] in
private theorem actual_center_has_no_new_marks_on_small_star {g : J → Set B}
    (U : J → Set B) (sub : ∀ j, U j ⊆ g j) (center : I → B) (label : J → P ⊕ I)
    (native : ∀ j i, center i ∈ g j → label j = .inr i)
    (i : I) (x : B) (exclude : ∀ j, center i ∉ g j → x ∉ g j) (j : J) (hx : x ∈ U j) :
    label j = .inr i := by
  by_cases h : center i ∈ g j
  · exact native j i h
  · exact (exclude j h (sub j hx)).elim

theorem actual_spin_sufficiently_near_each_original_center_all_active_native_stars_use_its_one_true_old_room
    (U g : J → Set B) (sub : ∀ j, U j ⊆ g j) (gc : ∀ j, IsClosed (g j))
    (center : I → B) (label : J → P ⊕ I)
    (native : ∀ j i, center i ∈ g j → label j = .inr i)
    (i : I) :
    ∃ W : Set B, IsOpen W ∧ center i ∈ W ∧ ∀ x ∈ W, ∀ j, x ∈ U j → label j = .inr i := by
  let W : Set B := ⋂ j : {j : J // center i ∉ g j}, (g j.val)ᶜ
  have Wo : IsOpen W :=
    isOpen_iInter_of_finite (fun j : {j : J // center i ∉ g j} => (gc j.val).isOpen_compl)
  have h : center i ∈ W := mem_iInter.mpr (fun j => j.property)
  refine ⟨W,Wo,h,?_⟩
  intro x hx
  exact actual_center_has_no_new_marks_on_small_star U sub center label native i x
    (fun j hj => mem_iInter.mp hx ⟨j,hj⟩)

theorem actual_spin_orthonormalizing_the_very_same_canonical_native_coframe_produces_the_identity_rotation
    (g : SpinRealMatrix) (s : ℝ) (ss : s*s=1)
    (sy : ∀ i j, g i j=g j i)
    (pos : ∀ v : Tangent, v≠0 → 0<spinPhysicalQuadratic g v) :
    actualSpinOrientedAnnularNormalize (actualPhysicalOrientedSpinCoframe s g)=1 := by
  obtain ⟨pair,_,gg,_,ds,_⟩ := actual_same_metric_oriented_frame_pair s ss g sy pos
  have pp : 0<(actualSpinCoframe g).det := (actual_spin_coframe_gram_positive g sy pos).2
  have ab : |s|=1 := by
    have q : (s-1)*(s+1)=0 := by nlinarith only [ss]
    rcases mul_eq_zero.mp q with h | h
    · have hs : s=1 := by linarith only [h]
      rw [hs,abs_one]
    · have hs : s= -1 := by linarith only [h]
      rw [hs,abs_neg,abs_one]
  have sg : restMassActualDetOrientation (actualPhysicalOrientedSpinCoframe s g).det=s := by
    rw [ds,rest_mass_actual_det_orientation_product]
    unfold restMassActualDetOrientation
    rw [ab,abs_of_pos pp,div_one,div_self pp.ne',mul_one]
  rw [actualSpinOrientedAnnularNormalize,sg,gg]
  exact pair

variable {M : Type*} [TopologicalSpace M]

theorem actual_spin_the_literal_old_cartesian_end_frame_extends_the_same_native_spin_lift_when_all_deep_stars_use_that_coordinate
    (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
    (F : ActualC30RMarkedSpinLift A) (e : OpenPartialHomeomorph M SpaceModel)
    (C : ActualTopologicalProductCollar M ActualEndUnitSphere) (base : C.U)
    (src : e.source = (C.U : Set M))
    (sv : ∀ p y, y∈(A.chart p).target → o.sign p y * o.sign p y=1)
    (sy : ∀ p y, y∈(A.chart p).target → ∀ i j, A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y, y∈(A.chart p).target → ∀ v : Tangent, v≠0 → 0<spinPhysicalQuadratic (A.metric p y) v)
    (native : ∀ p y, F.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y))
    (same : ∀ p x, x∈(A.chart p).source → x∈e.source → A.chart p =ᶠ[𝓝 x] e) :
    Nonempty (ActualGenuineWholeTailSpinFrame F e) := by
  classical
  have Q1 : nativeSpinQNorm actualSpinQOne=1 := by simp [nativeSpinQNorm,actualSpinQOne,dot]
  have Qreads (p r x : M) (hx : x∈e.source) (hp : x∈(A.chart p).source) (hr : x∈(A.chart r).source) :
      nativeSpinQMatrix (F.lift p r x)=1 := by
    obtain ⟨j,_,hand,gram⟩ := A.actual_two_restrictions_of_one_native_chart_have_identity_rotation_on_the_same_physical_gram
      o hp hr ((same p x hp hx).trans (same r x hr hx).symm)
    have G : F.coframe r (A.chart r x) = F.coframe p (A.chart p x) := by rw [native,native,hand,gram]
    have f := F.physical p r x hp hr
    change F.coframe r (A.chart r x) * actualSpatialJacobian (A.transition p r) (A.chart p x) =
      nativeSpinQMatrix (F.lift p r x) * F.coframe p (A.chart p x) at f
    rw [j,Matrix.mul_one,G] at f
    let g := A.metric p (A.chart p x)
    let s := o.sign p (A.chart p x)
    let B := actualPhysicalOrientedSpinFrame s g
    have py := (A.chart p).map_source hp
    have h : F.coframe p (A.chart p x)*B=1 := by
      rw [native]
      exact (actual_same_metric_oriented_frame_pair s (sv p _ py) g (sy p _ py) (pos p _ py)).1
    calc
      _ = nativeSpinQMatrix (F.lift p r x) * (F.coframe p (A.chart p x)*B) := by rw [h,Matrix.mul_one]
      _ = F.coframe p (A.chart p x)*B := by rw [← Matrix.mul_assoc,← f]
      _ = 1 := h
  let E : ActualSpinLocalReadOfIndependentCollarFrame F.asPhysicalPrelift := {
    window := e.source, op := e.open_source, reference := fun _ _ => actualSpinQOne,
    continuous := fun _ _ _ _ => continuousAt_const, unit := fun _ _ _ _ => Q1,
    reads := fun p r x hx hp hr => by
      change nativeSpinQMatrix (F.lift p r x)*nativeSpinQMatrix actualSpinQOne=nativeSpinQMatrix actualSpinQOne
      rw [Qreads p r x hx hp hr,Matrix.one_mul] }
  obtain ⟨q,loc,_,un,comp⟩ :=
    actual_spin_the_external_spherical_frame_really_extends_the_global_native_spin_lift_with_locally_constant_signs_in_every_old_star F C base E src
  let g : SpaceModel → C.U := fun y => if h : e.symm y ∈ (C.U:Set M) then ⟨e.symm y,h⟩ else base
  have read (y : SpaceModel) (hy : y ∈ e.target) : (g y).val = e.symm y := by
    have h : e.symm y ∈ (C.U:Set M) := src ▸ e.map_target hy
    unfold g
    split
    · rfl
    · rename_i hn
      exact (hn h).elim
  have gc (y : SpaceModel) (hy : y ∈ e.target) : ContinuousAt g y := by
    have v : ContinuousAt (fun z => (g z).val) y := (e.continuousAt_symm hy).congr_of_eventuallyEq
      ((e.open_target.eventually_mem hy).mono (fun z hz => read z hz))
    exact tendsto_subtype_rng.mpr v
  let Q := fun p y => actualSpinLiftSign (q p (g y)) actualSpinQOne
  have small (p : M) (y : SpaceModel) (hy : y∈(actualSpinAnnularChartOverlap e (A.chart p) : Set SpaceModel)) :
      Q p =ᶠ[𝓝 y] (fun _ => Q p y) := by
    have hp : (g y).val∈(A.chart p).source := by rw [read y hy.1]; exact hy.2
    exact ((loc p (g y) hp).comp_tendsto (gc y hy.1)).mono
      (fun _ hz => congrArg (fun z => actualSpinLiftSign z actualSpinQOne) hz)
  have givenWindow (x:M) (hx:x∈e.source) : x∈C.U := (Set.ext_iff.mp src x).mp hx
  have pin (x : M) (hx : x∈e.source) : g (e x)=⟨x,givenWindow x hx⟩ :=
    Subtype.ext ((read (e x) (e.map_source hx)).trans (e.left_inv hx))
  refine ⟨⟨Q,?_,?_,?_,?_,?_⟩⟩
  · intro p y hy
    exact (contDiffAt_const.congr_of_eventuallyEq ((small p y hy).mono (fun _ h => congrArg Prod.fst h))).contDiffWithinAt
  · intro p i y hy
    exact (contDiffAt_const.congr_of_eventuallyEq ((small p y hy).mono (fun _ h => congrArg (fun v => v.2 i) h))).contDiffWithinAt
  · intro p x hx hp
    change nativeSpinQNorm (actualSpinLiftSign (q p (g (e x))) actualSpinQOne)=1
    rw [pin x hx]
    exact (un p ⟨x,givenWindow x hx⟩ hp).1
  · intro p x hx hp
    have R : nativeSpinQMatrix (Q p (e x)) = 1 := by
      change nativeSpinQMatrix (actualSpinLiftSign (q p (g (e x))) actualSpinQOne)=1
      rw [pin x hx]
      exact ((un p ⟨x,givenWindow x hx⟩ hp).2).trans actual_native_quaternion_matrix_one
    have bt : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [ContinuousAt,e.left_inv hx] using (e.continuousAt_symm (e.map_source hx))
    have readEq : actualSpinAnnularForward e (A.chart p) =ᶠ[𝓝 (e x)] (id : SpaceModel → SpaceModel) := by
      filter_upwards [(same p x hp hx).comp_tendsto bt,e.open_target.eventually_mem (e.map_source hx)] with z hz he
      exact hz.trans (e.right_inv he)
    have j : actualSpinAnnularDerivative e (A.chart p) (e x)=1 := by
      unfold actualSpinAnnularDerivative
      rw [readEq.fderiv_eq,fderiv_id]
      ext i k
      rw [actual_spatial_transfer_axis]
      change (if k=i then (1:ℝ) else 0)=_
      simp [Matrix.one_apply,eq_comm]
    rw [R]
    change 1 = actualSpinOrientedAnnularNormalize
      (F.coframe p (A.chart p (e.symm (e x))) *
        actualSpinAnnularDerivative e (A.chart p) (e x))
    rw [e.left_inv hx,j,Matrix.mul_one,native]
    let w := A.chart p x
    exact (actual_spin_orthonormalizing_the_very_same_canonical_native_coframe_produces_the_identity_rotation
      (A.metric p w) (o.sign p w) (sv p w ((A.chart p).map_source hp)) (sy p w ((A.chart p).map_source hp))
      (pos p w ((A.chart p).map_source hp))).symm
  · intro p r x hx hp hr
    change nativeSpinQProduct (F.lift p r x) (actualSpinLiftSign (q p (g (e x))) actualSpinQOne)=
      actualSpinLiftSign (q r (g (e x))) actualSpinQOne
    rw [pin x hx]
    exact comp p r ⟨x,givenWindow x hx⟩ hp hr

#print axioms actual_spin_sufficiently_near_each_original_center_all_active_native_stars_use_its_one_true_old_room
#print axioms actual_spin_orthonormalizing_the_very_same_canonical_native_coframe_produces_the_identity_rotation
#print axioms actual_spin_the_literal_old_cartesian_end_frame_extends_the_same_native_spin_lift_when_all_deep_stars_use_that_coordinate
end
end EMClassification.Tod3.SpinObstruction