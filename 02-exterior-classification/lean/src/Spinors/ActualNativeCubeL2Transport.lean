import integration_tod3.SpinActualSpaceCubeVolume
import integration_tod3.SpinActualAnnihilatorHMinusOneSource

/-! The same original local spin section is carried through the true
Lebesgue-measure-preserving chart. The reverse transfer is for its
actual localized a.e. representative, not for an arbitrary reader. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ENNReal
noncomputable section

def ActualNativeSpinLocalL2 (U : Set SpaceModel) (u : SpaceModel→Spin) : Prop :=
  (∀ a,MemLp (fun y=>(u y a).re) 2 ((volume : Measure SpaceModel).restrict U)) ∧
    (∀ a,MemLp (fun y=>(u y a).im) 2 ((volume : Measure SpaceModel).restrict U))

theorem actual_native_spin_LocalL2_restrict
    {U V : Set SpaceModel} (UV : U⊆V) {u : SpaceModel→Spin}
    (h : ActualNativeSpinLocalL2 V u) : ActualNativeSpinLocalL2 U u :=
  ⟨fun a=>(h.1 a).mono_measure (Measure.restrict_mono UV le_rfl),
    fun a=>(h.2 a).mono_measure (Measure.restrict_mono UV le_rfl)⟩

theorem actual_cube_restricted_measure_equiv_symm (V : Set CubePoint) (Vm : MeasurableSet V) :
    MeasurePreserving actualSpaceCubeEquiv.symm (cubeLebesgue.restrict V)
      ((volume : Measure SpaceModel).restrict (actualSpaceCubeEquiv ⁻¹' V)) := by
  have M := actual_spaceCubeEquiv_preserves_cube_restrict V Vm
  refine ⟨actualSpaceCubeEquiv.symm.measurable,?_⟩
  rw [←M.map_eq,Measure.map_map actualSpaceCubeEquiv.symm.measurable actualSpaceCubeEquiv.measurable]
  have E : (actualSpaceCubeEquiv.symm : CubePoint→SpaceModel) ∘ actualSpaceCubeEquiv=id := by
    funext y
    exact actualSpaceCubeEquiv.symm_apply_apply y
  rw [E,Measure.map_id]

theorem actual_native_spin_LocalL2_writes_cube
    (V : Opens CubePoint) (u : SpaceModel→Spin)
    (h : ActualNativeSpinLocalL2 (actualSpaceCubeEquiv ⁻¹' (V : Set CubePoint)) u) :
    writtenSpinLocalL2 V (fun y=>u (actualSpaceCubeCL.symm y)) := by
  have M := actual_cube_restricted_measure_equiv_symm V V.isOpen.measurableSet
  have E (y : CubePoint) : actualSpaceCubeEquiv.symm y=actualSpaceCubeCL.symm y := by
    apply actualSpaceCubeCL.injective
    rw [←actual_spaceCubeEquiv_sameCL,actualSpaceCubeEquiv.apply_symm_apply,actualSpaceCubeCL.apply_symm_apply]
  intro a
  constructor
  · have q := (h.1 a).comp_measurePreserving M
    change MemLp (fun y=>(u (actualSpaceCubeEquiv.symm y) a).re) 2 (cubeLebesgue.restrict V) at q
    simpa only [E] using q
  · have q := (h.2 a).comp_measurePreserving M
    change MemLp (fun y=>(u (actualSpaceCubeEquiv.symm y) a).im) 2 (cubeLebesgue.restrict V) at q
    simpa only [E] using q

theorem actual_cube_spin_representative_back_to_native
    (V : Opens CubePoint) (u : SpaceModel→Spin) (q : CubePoint→Spin)
    (hq : q=ᵐ[cubeLebesgue.restrict V] fun y=>u (actualSpaceCubeCL.symm y)) :
    (fun x=>q (actualSpaceCubeCL x))=ᵐ[(volume : Measure SpaceModel).restrict
      (actualSpaceCubeEquiv ⁻¹' (V : Set CubePoint))] u := by
  have M := actual_spaceCubeEquiv_preserves_cube_restrict V V.isOpen.measurableSet
  have P := M.quasiMeasurePreserving.ae_eq_comp hq
  change (fun x=>q (actualSpaceCubeEquiv x))=ᵐ[(volume : Measure SpaceModel).restrict
    (actualSpaceCubeEquiv ⁻¹' (V : Set CubePoint))] fun x=>u (actualSpaceCubeCL.symm (actualSpaceCubeEquiv x)) at P
  simpa only [actual_spaceCubeEquiv_sameCL,actualSpaceCubeCL.symm_apply_apply] using P

#print axioms actual_native_spin_LocalL2_writes_cube
#print axioms actual_cube_spin_representative_back_to_native
end
end EMClassification.Tod3.SpinClifford
