import integration_tod3.SpinActualPeriodicByParts
import integration_tod3.SpinActualSpaceCubeVolume
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! The real physical product cube of side one and the actual
three-dimensional harmonic-analysis torus have the same measure,
via the ordered coordinates and the unique Ioc representative. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

abbrev ActualUnitTorus := UnitAddTorus (Fin 3)

def cubeAxisPiEquiv : (Fin 3→ℝ) ≃ᵐ CubePoint :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3=>ℝ) (2:Fin 3)).trans
    (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2=>ℝ))).trans
      (MeasurableEquiv.prodComm : ℝ×(ℝ×ℝ) ≃ᵐ (ℝ×ℝ)×ℝ)))

def unitPhysicalCubeTorus (x : CubePoint) : ActualUnitTorus :=
  fun i=>((cubeAxisPiEquiv.symm x i : ℝ) : UnitAddCircle)

theorem cubeAxisPi_cycle_read (x : Fin 3→ℝ) :
    cubeAxisPiEquiv x=((x 0,x 1),x 2) := rfl

theorem cubeAxisPi_symm_read (x : CubePoint) :
    cubeAxisPiEquiv.symm x= ![x.1.1,x.1.2,x.2] := by
  apply cubeAxisPiEquiv.injective
  rw [MeasurableEquiv.apply_symm_apply,cubeAxisPi_cycle_read]
  rfl

theorem cubeAxisPi_measurePreserving :
    MeasurePreserving cubeAxisPiEquiv (volume : Measure (Fin 3→ℝ)) cubeLebesgue := by
  have B := volume_preserving_piFinSuccAbove (fun _ : Fin 3=>ℝ) (2:Fin 3)
  have C := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2=>ℝ))
  have D : MeasurePreserving (Prod.swap : ℝ×(ℝ×ℝ)→CubePoint)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) cubeLebesgue :=
    Measure.measurePreserving_swap
  exact (D.comp C).comp B

theorem unitPhysicalCubeTorus_measurePreserving :
    MeasurePreserving unitPhysicalCubeTorus (actualCubePeriodMeasure 1)
      (volume : Measure ActualUnitTorus) := by
  classical
  let Q := {x : Fin 3→ℝ | ∀ i,x i∈Ioc 0 1}
  have Me : MeasurableSet Q := MeasurableSet.univ_pi' (fun _=>measurableSet_Ioc)
  have E : cubeAxisPiEquiv.symm ⁻¹' Q=cubeCell 0 0 0 1 := by
    ext x
    change (∀ i : Fin 3,cubeAxisPiEquiv.symm x i∈Ioc 0 1) ↔ _
    rw [cubeAxisPi_symm_read]
    simp only [cubeCell,zero_add,mem_prod]
    constructor
    · intro h
      exact ⟨⟨h 0,h 1⟩,h 2⟩
    · intro h i
      fin_cases i
      · exact h.1.1
      · exact h.1.2
      · exact h.2
  have mP := cubeAxisPi_measurePreserving.symm
  have rP : MeasurePreserving cubeAxisPiEquiv.symm (actualCubePeriodMeasure 1)
      (volume.restrict Q) := by
    refine ⟨mP.measurable,?_⟩
    ext s hs
    unfold actualCubePeriodMeasure
    rw [Measure.map_apply mP.measurable hs,Measure.restrict_apply (mP.measurable hs),
      Measure.restrict_apply hs,←E,←Set.preimage_inter,←mP.map_eq,
      Measure.map_apply mP.measurable (hs.inter Me)]
  let L : (Fin 3→ℝ)→ActualUnitTorus := fun x i=>(x i : UnitAddCircle)
  have mL : MeasurePreserving L (volume.restrict Q) (volume : Measure ActualUnitTorus) := by
    have V := measurePreserving_pi _ _ (fun _ : Fin 3=>UnitAddCircle.measurePreserving_mk 0)
    have H : volume.restrict Q=Measure.pi (fun _ : Fin 3=>(volume : Measure ℝ).restrict (Ioc 0 1)) := by
      have QQ : Q=Set.univ.pi (fun _ : Fin 3=>Ioc (0:ℝ) 1) := by
        ext x
        simp [Q,Set.mem_pi]
      rw [QQ]
      exact Measure.restrict_pi_pi (fun _ : Fin 3=>(volume : Measure ℝ)) (fun _=>Ioc 0 1)
    rw [H]
    change MeasurePreserving (fun (x : Fin 3→ℝ) i=>(x i : UnitAddCircle))
      (Measure.pi (fun _ : Fin 3=>(volume : Measure ℝ).restrict (Ioc 0 1)))
      (Measure.pi (fun _ : Fin 3=>(volume : Measure UnitAddCircle)))
    simpa only [zero_add] using V
  exact mL.comp rP

def unitPhysicalTorusCube (t : ActualUnitTorus) : CubePoint :=
  cubeAxisPiEquiv (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3=>0) t).1

theorem unitPhysicalTorusCube_measurable : Measurable unitPhysicalTorusCube :=
  cubeAxisPiEquiv.measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3=>0)).measurable)

theorem unitPhysicalCubeTorus_rightInv :
    Function.RightInverse unitPhysicalTorusCube unitPhysicalCubeTorus := by
  intro t
  change (fun i=> ((cubeAxisPiEquiv.symm (cubeAxisPiEquiv 
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3=>0) t).1)) i : UnitAddCircle))=t
  rw [MeasurableEquiv.symm_apply_apply]
  exact (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3=>0)).symm_apply_apply t

theorem unitPhysicalCubeTorus_leftInvOn :
    Set.LeftInvOn unitPhysicalTorusCube unitPhysicalCubeTorus (cubeCell 0 0 0 1) := by
  intro x hx
  let y := cubeAxisPiEquiv.symm x
  have hy (i : Fin 3) : y i∈Ioc 0 (0+1) := by
    unfold y
    rw [cubeAxisPi_symm_read]
    fin_cases i
    · exact hx.1.1
    · exact hx.1.2
    · exact hx.2
  let Y : {z : Fin 3→ℝ // ∀ i,z i∈Ioc 0 (0+1)} := ⟨y,hy⟩
  have E : unitPhysicalCubeTorus x=(UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3=>0)).symm Y := rfl
  unfold unitPhysicalTorusCube
  rw [E,(UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3=>0)).apply_symm_apply]
  exact cubeAxisPiEquiv.apply_symm_apply x

theorem unitPhysicalTorusCube_measurePreserving :
    MeasurePreserving unitPhysicalTorusCube (volume : Measure ActualUnitTorus)
      (actualCubePeriodMeasure 1) := by
  have Q : MeasurableSet (cubeCell 0 0 0 1) :=
    (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  refine ⟨unitPhysicalTorusCube_measurable,?_⟩
  rw [←unitPhysicalCubeTorus_measurePreserving.map_eq,Measure.map_map unitPhysicalTorusCube_measurable
    unitPhysicalCubeTorus_measurePreserving.measurable]
  calc
    Measure.map (unitPhysicalTorusCube ∘ unitPhysicalCubeTorus) (actualCubePeriodMeasure 1) =
        Measure.map id (actualCubePeriodMeasure 1) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (μ:=cubeLebesgue) Q] with x hx
      exact unitPhysicalCubeTorus_leftInvOn hx
    _ = _ := Measure.map_id

#print axioms unitPhysicalCubeTorus_measurePreserving
#print axioms unitPhysicalCubeTorus_leftInvOn
#print axioms unitPhysicalTorusCube_measurePreserving
end
end EMClassification.Tod3.SpinWeak
