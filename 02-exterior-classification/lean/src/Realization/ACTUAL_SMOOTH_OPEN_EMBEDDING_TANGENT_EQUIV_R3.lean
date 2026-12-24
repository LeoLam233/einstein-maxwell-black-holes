import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TOD2_REALIZATION_ACTUAL_GLUE_SMOOTH_INCLUSION_AND_LOCAL_INVERSE_R4

/-! The actual tangent equivalence of an installed physical open
embedding has its true differential in BOTH directions. Consequently
the glued metric is not expressed in an independently picked frame. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {Y Z E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z]
  [IsManifold (modelWithCornersSelf ℝ E) ∞ Y]
  [IsManifold (modelWithCornersSelf ℝ E) ∞ Z]

theorem original_installed_actual_embedding_tangent_equivalence
    (f:Y→Z) (hf:IsOpenEmbedding f) (x:Y)
    (ad:installedOpenChart (E:=E) f hf x∈atlas E Z) :
    let I:=modelWithCornersSelf ℝ E
    let R:=(chartAt E x).symm∘installedOpenChart (E:=E) f hf x
    ∃J:E≃L[ℝ]E,J.toContinuousLinearMap=mfderiv I I f x ∧
      J.symm.toContinuousLinearMap=mfderiv I I R (f x) := by
  intro I R
  obtain ⟨F,B,Bx,LR,RL⟩:=original_installed_actual_smooth_inclusion_and_local_inverse f hf x ad
  have Fd : MDifferentiableAt I I f x := F.mdifferentiableAt (by simp)
  have Bd : MDifferentiableAt I I R (f x) := B.mdifferentiableAt (by simp)
  let A : E→L[ℝ]E := mfderiv I I f x
  let C : E→L[ℝ]E := mfderiv I I R (f x)
  have left (u:E) : C (A u)=u := by
    have eq : mfderiv I I (R∘f) x =
        (tangentSpaceCast I x ((R∘f) x)).toContinuousLinearMap ∘L mfderiv I I (id:Y→Y) x :=
      LR.mfderiv_eq
    rw [mfderiv_id] at eq
    have h : mfderiv I I (R∘f) x u=u :=
      congrArg (fun J:E→L[ℝ]E=>J u) eq
    exact (mfderiv_comp_apply x Bd Fd u).symm.trans h
  have right (u:E) : A (C u)=u := by
    have eq : mfderiv I I (f∘R) (f x)=
        (tangentSpaceCast I (f x) ((f∘R) (f x))).toContinuousLinearMap ∘L mfderiv I I (id:Z→Z) (f x) :=
      RL.mfderiv_eq
    rw [mfderiv_id] at eq
    have h : mfderiv I I (f∘R) (f x) u=u :=
      congrArg (fun J:E→L[ℝ]E=>J u) eq
    exact (mfderiv_comp_apply_of_eq (f x) Fd Bd Bx u).symm.trans h
  let J : E≃L[ℝ]E :=
    { toLinearEquiv :=
        { A.toLinearMap with
          invFun := C
          left_inv := left
          right_inv := right }
      continuous_toFun := A.continuous
      continuous_invFun := C.continuous }
  exact ⟨J,rfl,rfl⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_installed_actual_embedding_tangent_equivalence
