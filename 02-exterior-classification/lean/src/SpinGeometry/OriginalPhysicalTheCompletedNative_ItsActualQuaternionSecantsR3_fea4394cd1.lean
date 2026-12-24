import C30RSeatSpin.OriginalPhysicalTwoTrueClosedAngularDisksWithTheirSameRimRecognizeTheSameCarrierAsTheTopologicalSphereR5
import C30RSeatSpin.OriginalPhysicalTwoDifferentMarkedSpherePointsInTheSameOpenHemispherePayTheOddUnitSecantAndItsNonclosingLift

/-! Write the same doubled-disk sphere in the true three coordinate
slots appearing in the quaternion secant test. This changes only the
standard target coordinates; nothing about an angular marking is
assumed differentiable. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology PairedGeometry SpinClifford
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

def actualNativeAngularUnitSecantSphere : Set Tangent := {w | dot w w=1}

private def actualSphereTriple (p : (Prod ℝ Complex)) : Tangent :=
  ![p.1,p.2.re,p.2.im]

private def actualSphereComplexPair (w : Tangent) : (Prod ℝ Complex) :=
  (w 0,⟨w 1,w 2⟩)

private theorem actualAngularSphereTripleIsUnitIff (p : (Prod ℝ Complex)) :
    actualSphereTriple p∈actualNativeAngularUnitSecantSphere↔p∈actualTopologicalAngularStandardSphere := by
  change dot (actualSphereTriple p) (actualSphereTriple p)=1↔p.1^2+‖p.2‖^2=1
  let w := actualSphereTriple p
  have a : w 0=p.1 := rfl
  have b : w 1=p.2.re := rfl
  have c : w 2=p.2.im := rfl
  change w 0*w 0+w 1*w 1+w 2*w 2=1↔_
  rw [a,b,c,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith only [h]

def actualOriginalMarkedTopologicalSphereToUnitSecantSphere :
    actualTopologicalAngularStandardSphere ≃ₜ actualNativeAngularUnitSecantSphere :=
  { toFun := fun p=>⟨actualSphereTriple p.val,(actualAngularSphereTripleIsUnitIff p.val).2 p.property⟩
    invFun := fun w=>⟨actualSphereComplexPair w.val,by
      refine (actualAngularSphereTripleIsUnitIff _).1 ?_
      have id : actualSphereTriple (actualSphereComplexPair w.val)=w.val := by
        funext i
        fin_cases i <;> rfl
      rw [id]
      exact w.property⟩
    left_inv := fun p=>Subtype.ext (by apply Prod.ext <;> rfl)
    right_inv := fun w=>Subtype.ext (by funext i; fin_cases i <;> rfl)
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst.comp continuous_subtype_val
      · exact Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val)
      · exact Complex.continuous_im.comp (continuous_snd.comp continuous_subtype_val)
    continuous_invFun := by
      apply Continuous.subtype_mk
      have a : Continuous (fun w : Tangent=>w 0) := continuous_apply 0
      have b : Continuous (fun w : Tangent=>w 1) := continuous_apply 1
      have c : Continuous (fun w : Tangent=>w 2) := continuous_apply 2
      have cc : Continuous (fun w : Tangent=>(⟨w 1,w 2⟩:Complex)) := by
        exact Complex.equivRealProdCLM.symm.continuous.comp (b.prodMk c)
      exact (a.prodMk cc).comp continuous_subtype_val }

theorem the_same_old_angular_sphere_marking_yields_an_actual_continuous_unit_normal_in_the_secant_slots
    {X : Type*} [TopologicalSpace X] (h : X≃ₜ actualTopologicalAngularStandardSphere) :
    ∃ n : C(X,Tangent),Injective n ∧
      (∀x,dot (n x) (n x)=1) ∧
      ∀p : X,∀ᶠ q in 𝓝 p,0<dot (n p) (n q) := by
  let e := h.trans actualOriginalMarkedTopologicalSphereToUnitSecantSphere
  let n : C(X,Tangent) := ⟨fun x=>(e x).val,continuous_subtype_val.comp e.continuous⟩
  refine ⟨n,fun a b h=>e.injective (Subtype.ext h),fun x=>(e x).property,?_⟩
  intro p
  have cc : Continuous (fun q=>dot (n p) (n q)) := by
    unfold dot
    fun_prop
  have pos : 0<dot (n p) (n p) := by
    change 0<dot (e p).val (e p).val
    rw [show dot (e p).val (e p).val=1 from (e p).property]
    exact zero_lt_one
  exact cc.continuousAt (Ioi_mem_nhds pos)

#print axioms the_same_old_angular_sphere_marking_yields_an_actual_continuous_unit_normal_in_the_secant_slots
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
