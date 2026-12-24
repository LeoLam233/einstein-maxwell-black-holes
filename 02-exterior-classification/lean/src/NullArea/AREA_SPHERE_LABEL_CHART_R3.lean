import DOC_ACTUAL_UNIT_SPHERE_LIFT_R2
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4

open Set Filter Function
open scoped Topology Manifold ContDiff InnerProductSpace
namespace EMClassification
noncomputable section

abbrev LabelPlane := EuclideanSpace ℝ (Fin 2)
abbrev LabelPlaneModel := 𝓘(ℝ,LabelPlane)

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

def writtenSphereLabel (a : ActualEndUnitSphere) (z : LabelPlane) : SpaceModel :=
  ((extChartAt LabelPlaneModel a).symm z).val

theorem writtenSphereLabel_smooth (a : ActualEndUnitSphere) {z : LabelPlane}
    (hz : z ∈ (extChartAt LabelPlaneModel a).target) :
    ContDiffAt ℝ (1+1) (writtenSphereLabel a) z := by
  have hC : ContMDiff LabelPlaneModel CutModel (1+1)
    ((↑) : ActualEndUnitSphere → SpaceModel) := contMDiff_coe_sphere
  have he : ContMDiffAt LabelPlaneModel LabelPlaneModel (1+1)
      (extChartAt LabelPlaneModel a).symm z :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)
  exact (hC.contMDiffAt.comp z he).contDiffAt

theorem writtenSphereLabel_deriv_tangent (a : ActualEndUnitSphere) {z : LabelPlane}
    (hz : z ∈ (extChartAt LabelPlaneModel a).target) (v : LabelPlane) :
    inner ℝ (writtenSphereLabel a z) (fderiv ℝ (writtenSphereLabel a) z v) = 0 := by
  let e := extChartAt LabelPlaneModel a
  let y := e.symm z
  let i : ActualEndUnitSphere → SpaceModel := Subtype.val
  have hi : MDifferentiableAt LabelPlaneModel CutModel i y :=
    (contMDiff_coe_sphere (m:=1) y).mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt LabelPlaneModel LabelPlaneModel e.symm z :=
    ((contMDiffOn_extChartAt_symm a : ContMDiffOn LabelPlaneModel LabelPlaneModel 1
      e.symm e.target).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hd := mfderiv_comp z hi he
  rw [mfderiv_eq_fderiv] at hd
  have hm := congrArg (fun L : LabelPlane →L[ℝ] SpaceModel => L v) hd
  have hR : (mvfderiv LabelPlaneModel i y).range = (ℝ ∙ y.val)ᗮ :=
    range_mvfderiv_subtypeVal y
  have hmem : fderiv ℝ (writtenSphereLabel a) z v ∈ (mvfderiv LabelPlaneModel i y).range := by
    change fderiv ℝ (i ∘ e.symm) z v ∈ _
    rw [hm]
    exact ⟨mfderiv LabelPlaneModel LabelPlaneModel e.symm z v,rfl⟩
  rw [hR] at hmem
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem

theorem writtenSphereLabel_deriv_injective (a : ActualEndUnitSphere) {z : LabelPlane}
    (hz : z ∈ (extChartAt LabelPlaneModel a).target) :
    Injective (fderiv ℝ (writtenSphereLabel a) z) := by
  let e := extChartAt LabelPlaneModel a
  let y := e.symm z
  let i : ActualEndUnitSphere → SpaceModel := Subtype.val
  have hy : y ∈ e.source := e.map_target hz
  have hi : MDifferentiableAt LabelPlaneModel CutModel i y :=
    (contMDiff_coe_sphere (m:=1) y).mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt LabelPlaneModel LabelPlaneModel e.symm z :=
    ((contMDiffOn_extChartAt_symm a : ContMDiffOn LabelPlaneModel LabelPlaneModel 1
      e.symm e.target).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hfw : MDifferentiableAt LabelPlaneModel LabelPlaneModel e y :=
    mdifferentiableAt_extChartAt (I:=LabelPlaneModel) (x:=a) (by simpa only [e,extChartAt_source] using hy)
  have hl : e ∘ e.symm =ᶠ[𝓝 z] (id : LabelPlane → LabelPlane) :=
    ((isOpen_extChartAt_target a).eventually_mem hz).mono (fun _ hq => e.right_inv hq)
  have hId := mfderiv_comp z hfw he
  rw [hl.mfderiv_eq (I:=LabelPlaneModel) (I':=LabelPlaneModel),mfderiv_id] at hId
  have hInv : Injective (mfderiv LabelPlaneModel LabelPlaneModel e.symm z) := by
    intro u w heq
    have hh := congrArg (mfderiv LabelPlaneModel LabelPlaneModel e y) heq
    have hId' (v : LabelPlane) := congrArg (fun L : LabelPlane →L[ℝ] LabelPlane => L v) hId
    have hu : u = mfderiv LabelPlaneModel LabelPlaneModel e y
        (mfderiv LabelPlaneModel LabelPlaneModel e.symm z u) := hId' u
    have hw : w = mfderiv LabelPlaneModel LabelPlaneModel e y
        (mfderiv LabelPlaneModel LabelPlaneModel e.symm z w) := hId' w
    exact hu.trans (hh.trans hw.symm)
  change Injective (fderiv ℝ (i ∘ e.symm) z)
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hi he]
  exact (injective_mvfderiv_subtypeVal_sphere y).comp hInv

end
end EMClassification

#print axioms EMClassification.writtenSphereLabel_smooth
#print axioms EMClassification.writtenSphereLabel_deriv_tangent
#print axioms EMClassification.writtenSphereLabel_deriv_injective
