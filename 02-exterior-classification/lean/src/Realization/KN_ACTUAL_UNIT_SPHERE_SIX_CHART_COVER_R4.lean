import TOD2_REALIZATION_KN_ACTUAL_UNIT_SPHERE_ORIENTED_HEMISPHERE_R3
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Actual global charted sphere used by both exterior and collar.
The complete six-hemisphere atlas covers every unit direction,
and its target is the actual open Euclidean disk. -/
namespace EMClassification.KNConverse
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def knActualPermutedUnitDirection (e:Equiv.Perm (Fin 3)) (n:KNUnitDirection) : KNUnitDirection :=
  ⟨fun j=>n.val (e j),by
    calc
      _=spatialDot n.val n.val := by
        unfold spatialDot
        exact Fintype.sum_equiv e _ _ (fun _=>rfl)
      _=1 := n.property⟩

def knActualUnitDirectionPermutation (e:Equiv.Perm (Fin 3)) :
    KNUnitDirection ≃ₜ KNUnitDirection where
  toFun := knActualPermutedUnitDirection e
  invFun := knActualPermutedUnitDirection e.symm
  left_inv := by
    intro n
    apply Subtype.ext
    funext j
    exact congrArg n.val (e.apply_symm_apply j)
  right_inv := by
    intro n
    apply Subtype.ext
    funext j
    exact congrArg n.val (e.symm_apply_apply j)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (continuous_apply (e j)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (continuous_apply (e.symm j)).comp continuous_subtype_val

def knActualCyclicPoleMove : Fin 3→Equiv.Perm (Fin 3) :=
  ![(Equiv.swap 1 2).trans (Equiv.swap 0 1),
    (Equiv.swap 0 1).trans (Equiv.swap 1 2),
    Equiv.refl _]

theorem kn_actual_cyclic_pole_move_reads_axis (j:Fin 3) :
    knActualCyclicPoleMove j 2=j := by
  fin_cases j <;> decide

def knActualSphereHemisphereChart (j:Fin 3) (s:Bool) :
    OpenPartialHomeomorph KNUnitDirection (ℝ×ℝ) :=
  (knActualUnitDirectionPermutation (knActualCyclicPoleMove j)).toOpenPartialHomeomorph.trans
    (knOriginalOrientedHemisphere (if s then 1 else -1) (by cases s <;> simp))

theorem kn_actual_sphere_hemisphere_mem_source
    (j:Fin 3) (s:Bool) (n:KNUnitDirection) :
    n∈(knActualSphereHemisphereChart j s).source ↔
    0<(if s then 1 else -1)*n.val j := by
  unfold knActualSphereHemisphereChart
  rw [OpenPartialHomeomorph.trans_source]
  change (n∈(Set.univ : Set KNUnitDirection) ∧
    0<(if s then 1 else -1)*n.val (knActualCyclicPoleMove j 2)) ↔ _
  rw [kn_actual_cyclic_pole_move_reads_axis]
  simp

theorem kn_actual_sphere_six_hemispheres_cover (n:KNUnitDirection) :
    ∃j:Fin 3,∃s:Bool,n∈(knActualSphereHemisphereChart j s).source := by
  obtain ⟨j,nj⟩ : ∃i:Fin 3,n.val i≠0 := by
    by_contra! D
    have H := n.property
    unfold spatialDot at H
    simp only [D,mul_zero,Finset.sum_const_zero,zero_ne_one] at H
  rcases lt_or_gt_of_ne nj with M|P
  · exact ⟨j,false,(kn_actual_sphere_hemisphere_mem_source j false n).2 (by simp;linarith only [M])⟩
  · exact ⟨j,true,(kn_actual_sphere_hemisphere_mem_source j true n).2 (by simpa using P)⟩

@[instance_reducible] def knOriginalUnitSphereChartedSpace :
    ChartedSpace (ℝ×ℝ) KNUnitDirection := by
  classical
  let A := fun p:(Fin 3×Bool)=>knActualSphereHemisphereChart p.1 p.2
  let sel := fun n:KNUnitDirection=>
    Classical.choose (kn_actual_sphere_six_hemispheres_cover n)
  let side := fun n:KNUnitDirection=>
    Classical.choose (Classical.choose_spec (kn_actual_sphere_six_hemispheres_cover n))
  exact
    { atlas := range A
      chartAt := fun n=>A (sel n,side n)
      mem_chart_source := fun n=>
        Classical.choose_spec (Classical.choose_spec (kn_actual_sphere_six_hemispheres_cover n))
      chart_mem_atlas := fun n=>⟨(sel n,side n),rfl⟩ }

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_sphere_six_hemispheres_cover
#print axioms EMClassification.KNConverse.knOriginalUnitSphereChartedSpace