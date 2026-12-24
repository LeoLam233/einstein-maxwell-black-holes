import TOD2_NORM_ORIGINAL_FIXED_TRANSVERSE_MIXED_SOURCE
import TOD4_LOCAL_POINCARE_R2

/-! Produce one genuine Maxwell potential on the whole
normalized transverse collar. Only the collar needs to
be convex; no theorem about global DOC orientation or
simple connectivity is used in section 2. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 2000000

def normOriginalTransverseUnitCollar (η : ℝ) : Set NormTransverseCylinder :=
  {x | x.1∈Ioo (-η) η}

theorem norm_original_transverse_collar_is_open_convex (η : ℝ) :
    IsOpen (normOriginalTransverseUnitCollar η) ∧
    Convex ℝ (normOriginalTransverseUnitCollar η) := by
  let L := ContinuousLinearMap.fst ℝ ℝ NormPlane
  change IsOpen (L ⁻¹' Ioo (-η) η) ∧ Convex ℝ (L ⁻¹' Ioo (-η) η)
  exact ⟨isOpen_Ioo.preimage L.continuous,(convex_Ioo _ _).linear_preimage L.toLinearMap⟩

theorem norm_same_physical_collar_complex_primitive
    (η : ℝ) (A B : SectionCovector NormTransverseCylinder)
    (regA : DifferentiableOn ℝ A (normOriginalTransverseUnitCollar η))
    (regB : DifferentiableOn ℝ B (normOriginalTransverseUnitCollar η))
    (dA : ∀x∈normOriginalTransverseUnitCollar η,∀u v,sectionExteriorAt A x u v=0)
    (dB : ∀x∈normOriginalTransverseUnitCollar η,∀u v,sectionExteriorAt B x u v=0) :
    ∃Φ:NormTransverseCylinder→ℂ,
      ∀x∈normOriginalTransverseUnitCollar η,DifferentiableAt ℝ Φ x ∧
        ∀u,fderiv ℝ Φ x u=(A x u:ℂ)+Complex.I*(B x u:ℂ) := by
  let O := normOriginalTransverseUnitCollar η
  obtain ⟨op,cv⟩ := norm_original_transverse_collar_is_open_convex η
  have symA (x : NormTransverseCylinder) (hx : x∈O) (u v : NormTransverseCylinder) :
      fderiv ℝ A x u v=fderiv ℝ A x v u :=
    sub_eq_zero.mp (dA x hx u v)
  have symB (x : NormTransverseCylinder) (hx : x∈O) (u v : NormTransverseCylinder) :
      fderiv ℝ B x u v=fderiv ℝ B x v u :=
    sub_eq_zero.mp (dB x hx u v)
  obtain ⟨P,hP⟩ := cv.exists_forall_hasFDerivAt_of_fderiv_symmetric op regA symA
  obtain ⟨Q,hQ⟩ := cv.exists_forall_hasFDerivAt_of_fderiv_symmetric op regB symB
  let Φ : NormTransverseCylinder→ℂ := fun x=>(P x:ℂ)+Complex.I*(Q x:ℂ)
  refine ⟨Φ,fun x hx=>?_⟩
  have re := Complex.ofRealCLM.hasFDerivAt.comp x (hP x hx)
  have im := (Complex.ofRealCLM.hasFDerivAt.comp x (hQ x hx)).const_smul Complex.I
  have h : HasFDerivAt Φ _ x := re.add im
  exact ⟨h.differentiableAt,fun u=>congrArg (fun D:NormTransverseCylinder→L[ℝ]ℂ=>D u) h.fderiv⟩

end
end EMClassification
#print axioms EMClassification.norm_original_transverse_collar_is_open_convex
#print axioms EMClassification.norm_same_physical_collar_complex_primitive

