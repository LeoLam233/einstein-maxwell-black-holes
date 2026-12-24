import C30RSeatSpin.OriginalPhysicalEachActualAngularFaceHasItsOwnRoundDiskAndTrueLocalBoundaryArcR2
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Stereography is on the actual circular rim of the same round-disk
coordinate. Through its boundary restriction it gives real local
charts on the physical frontier itself. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric WithLp
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Disk" => closedBall (0:ℂ) 1
local notation "Rim" => sphere (0:ℂ) 1

def ActualOriginalRoundAngularCell.nativePhysicalFrontierHomeomorphism
    {X : Type*} [TopologicalSpace X] {W : Set X} (D : ActualOriginalRoundAngularCell W) :
    Rim ≃ₜ frontier W := by
  let A (x : Rim) : Disk := ⟨x.val,sphere_subset_closedBall x.property⟩
  let B (y : frontier W) : closure W := ⟨y.val,y.property.1⟩
  have same (y : frontier W) : (D.disk.symm (B y)).val∈Rim :=
    (D.exactFrontier (D.disk.symm (B y))).2 (by rw [D.disk.apply_symm_apply]; exact y.property)
  have cA : Continuous A := continuous_subtype_val.subtype_mk _
  have cB : Continuous B := continuous_subtype_val.subtype_mk _
  refine {
    toFun := fun x=>⟨(D.disk (A x)).val,(D.exactFrontier (A x)).1 x.property⟩
    invFun := fun y=>⟨(D.disk.symm (B y)).val,same y⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := (continuous_subtype_val.comp (D.disk.continuous.comp cA)).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp (D.disk.symm.continuous.comp cB)).subtype_mk _ }
  · intro x
    have h := congrArg Subtype.val (D.disk.symm_apply_apply (A x))
    exact Subtype.ext h
  · intro x
    have h := congrArg Subtype.val (D.disk.apply_symm_apply (B x))
    exact Subtype.ext h

def nativeEuclideanRealLineHomeomorphism : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun x := x 0
  invFun y := WithLp.toLp 2 (fun _=>y)
  left_inv := by
    intro x
    apply (PiLp.homeomorph 2 (fun _ : Fin 1=>ℝ)).injective
    funext i
    fin_cases i
    rfl
  right_inv := fun _=>rfl
  continuous_toFun := PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0
  continuous_invFun := (PiLp.homeomorph 2 (fun _ : Fin 1=>ℝ)).symm.continuous.comp
    (continuous_pi (fun _=>continuous_id))

theorem ActualOriginalRoundAngularCell.the_same_original_circle_frontier_has_a_real_open_local_chart_at_every_actual_boundary_point
    {X : Type*} [TopologicalSpace X] {W : Set X} (D : ActualOriginalRoundAngularCell W)
    (p : frontier W) :
    ∃ e : OpenPartialHomeomorph (frontier W) ℝ,p∈e.source ∧ e.target=univ := by
  letI : Fact (Module.finrank ℝ ℂ=1+1) := ⟨Complex.finrank_real_complex⟩
  let F := D.nativePhysicalFrontierHomeomorphism
  let z := F.symm p
  let E := stereographic' 1 (-z)
  have enter : z∈E.source := by
    rw [show E.source={-z}ᶜ from stereographic'_source (-z)]
    exact ne_neg_of_mem_unit_sphere ℝ z
  let e := (F.symm.toOpenPartialHomeomorph.trans E).trans
    nativeEuclideanRealLineHomeomorphism.toOpenPartialHomeomorph
  have out : E.target=univ := stereographic'_target (-z)
  refine ⟨e,?_ ,?_⟩
  · have exactSource : e.source=F.symm.toOpenPartialHomeomorph ⁻¹' E.source := by
      simp only [e,OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source,
        preimage_univ,inter_univ,univ_inter]
    rw [exactSource]
    change F.symm.toOpenPartialHomeomorph p∈E.source
    have read : F.symm.toOpenPartialHomeomorph p=z := rfl
    rw [read]
    exact enter
  · simp [e,OpenPartialHomeomorph.trans_target,out]

#print axioms ActualOriginalRoundAngularCell.nativePhysicalFrontierHomeomorphism
#print axioms ActualOriginalRoundAngularCell.the_same_original_circle_frontier_has_a_real_open_local_chart_at_every_actual_boundary_point
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
