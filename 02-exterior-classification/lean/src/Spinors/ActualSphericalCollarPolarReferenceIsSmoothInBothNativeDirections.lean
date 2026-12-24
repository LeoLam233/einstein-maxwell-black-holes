import integration_tod3.SpinActualOriginalSphericalCollarUsesOneNativeAnnularSpatialChart
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! The single annular reference of a physical cylindrical end is
smooth across the whole angular sphere, including the poles. Its
inverse has the actual height lower+|y| and direction y/|y|. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Metric Function SpinClifford Tod4
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

abbrev actualSpinHeightOpen (b:ℝ) : TopologicalSpace.Opens ℝ:=⟨Ioi b,isOpen_Ioi⟩
abbrev actualSpinPuncturedOpen : TopologicalSpace.Opens SpaceModel:=⟨{0}ᶜ,isOpen_compl_singleton⟩

theorem actual_spin_reference_polar_diffeomorphism_has_true_smooth_forward_and_inverse (b:ℝ) :
    letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨finrank_euclideanSpace_fin⟩
    let U:=actualSpinHeightOpen b
    let P:=actualSpinPuncturedOpen
    let e:ActualEndUnitSphere×U≃ₜP:=actualSpinSphericalPolarAnnulus b
    ContMDiff ((𝓡 2).prod RModel) 𝓘(ℝ,SpaceModel) ∞ e ∧
      ContMDiff 𝓘(ℝ,SpaceModel) ((𝓡 2).prod RModel) ∞ e.symm ∧
      ∀y:P,(e.symm y).1.val=‖y.val‖⁻¹ • y.val ∧ (e.symm y).2.val=‖y.val‖+b := by
  let _ : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  intro U P e
  let J:=(𝓡 2).prod RModel
  have angle:ContMDiff J 𝓘(ℝ,SpaceModel) ∞ (fun x:ActualEndUnitSphere×U=>x.1.val) :=
    (contMDiff_coe_sphere:ContMDiff (𝓡 2) 𝓘(ℝ,SpaceModel) ∞ (Subtype.val:ActualEndUnitSphere→SpaceModel)).comp contMDiff_fst
  have radius:ContMDiff J RModel ∞ (fun x:ActualEndUnitSphere×U=>x.2.val-b) :=
    ((contMDiff_subtype_val (I:=RModel) (U:=U)).comp contMDiff_snd).sub contMDiff_const
  have fd:ContMDiff J 𝓘(ℝ,SpaceModel) ∞ (fun x:ActualEndUnitSphere×U=>(e x).val) := radius.smul angle
  have valS:ContMDiff 𝓘(ℝ,SpaceModel) 𝓘(ℝ,SpaceModel) ∞ (Subtype.val:P→SpaceModel):=contMDiff_subtype_val (I:=𝓘(ℝ,SpaceModel)) (U:=P)
  have nz (x:P) : x.val≠0 := x.property
  have normS:ContMDiff 𝓘(ℝ,SpaceModel) RModel ∞ (fun x:P=>‖x.val‖):=by
    intro x
    exact ((contDiffAt_norm ℝ (nz x):ContDiffAt ℝ ∞ (fun z:SpaceModel=>‖z‖) x.val).contMDiffAt).comp x valS.contMDiffAt
  have normal:ContMDiff 𝓘(ℝ,SpaceModel) 𝓘(ℝ,SpaceModel) ∞ (fun x:P=>‖x.val‖⁻¹ • x.val):=
    (normS.inv₀ (fun x=>norm_ne_zero_iff.mpr (nz x))).smul valS
  have rd (y:P) : (e.symm y).1.val=‖y.val‖⁻¹ • y.val ∧ (e.symm y).2.val=‖y.val‖+b := by
    constructor
    · change (1:ℝ) • (‖y.val‖⁻¹ • y.val)=_;rw [one_smul]
    · change ‖y.val‖/1+b=_;rw [div_one]
  have nS:ContMDiff 𝓘(ℝ,SpaceModel) 𝓘(ℝ,SpaceModel) ∞ (fun x:P=>(e.symm x).1.val):=by
    rw [show (fun x:P=>(e.symm x).1.val)=(fun x:P=>‖x.val‖⁻¹ • x.val) from funext fun x=>(rd x).1];exact normal
  have wS:ContMDiff 𝓘(ℝ,SpaceModel) RModel ∞ (fun x:P=>(e.symm x).2.val):=by
    rw [show (fun x:P=>(e.symm x).2.val)=(fun x:P=>‖x.val‖+b) from funext fun x=>(rd x).2];exact normS.add contMDiff_const
  have dir:ContMDiff 𝓘(ℝ,SpaceModel) (𝓡 2) ∞ (fun x:P=>(e.symm x).1):=nS.codRestrict_sphere (fun x=>(e.symm x).1.property)
  have ht:ContMDiff 𝓘(ℝ,SpaceModel) RModel ∞ (fun x:P=>(e.symm x).2):=(ContMDiff.subtypeVal_comp_iff U _).mp wS
  exact ⟨(ContMDiff.subtypeVal_comp_iff P _).mp fd,ContMDiff.prodMk (M':=ActualEndUnitSphere) (N':=↥U) dir ht,rd⟩

#print axioms actual_spin_reference_polar_diffeomorphism_has_true_smooth_forward_and_inverse
end
end EMClassification.Tod3.SpinObstruction