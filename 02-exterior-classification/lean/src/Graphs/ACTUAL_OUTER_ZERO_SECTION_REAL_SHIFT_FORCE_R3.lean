import TOD4_GRAPH_ACTUAL_OUTER_NONCIRCULAR_TRUE_DRIFT_R2
import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4

/-! The exact forcing of the zero section is a differentiated
product with a genuinely off-diagonal inverse-metric slot.
A large diagonal mass monopole does not create forcing. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphOuterZeroWrittenPoint (x : SpaceModel) : SpaceTimeModel :=
  actualAxisRepack.symm ((0:ℝ),x)

def actualGraphOuterSameStationaryFlux
    (G : Cov2) (i : Ix3) (q : SpaceModel×SpaceModel) : ℝ :=
  actualGraphVerticalFrozenJetFlux G i.succ (q.1,0,q.2)

def actualGraphOuterActualZeroFluxFactor (G : Cov2) (x : SpaceModel) : ℝ :=
  chartVolumeDensity G (actualGraphOuterZeroWrittenPoint x)/
    Real.sqrt (-((G (actualGraphOuterZeroWrittenPoint x))⁻¹) 0 0)

def actualGraphOuterActualZeroFluxShiftSlot (G : Cov2) (i : Ix3) (x : SpaceModel) : ℝ :=
  ((G (actualGraphOuterZeroWrittenPoint x))⁻¹) i.succ 0

theorem actualGraph_outer_native_zero_flux_has_only_same_shift_slots
    (G : Cov2) (i : Ix3) (x : SpaceModel) :
    actualGraphOuterSameStationaryFlux G i (x,0)=
      -(actualGraphOuterActualZeroFluxFactor G x*actualGraphOuterActualZeroFluxShiftSlot G i x) := by
  let p := actualGraphOuterZeroWrittenPoint x
  change chartVolumeDensity G p * stationaryGraphNormalCoord G (fun _ _=>0) p i.succ=_
  unfold stationaryGraphNormalCoord stationaryGraphPressure actualGraphOuterActualZeroFluxFactor
    actualGraphOuterActualZeroFluxShiftSlot
  simp only [mul_zero,Finset.sum_const_zero,sub_zero,add_zero,zero_sub]
  change chartVolumeDensity G p * (-((G p)⁻¹) i.succ 0/Real.sqrt (-((G p)⁻¹) 0 0))=
    -(chartVolumeDensity G p/Real.sqrt (-((G p)⁻¹) 0 0)*((G p)⁻¹) i.succ 0)
  ring

theorem actualGraph_outer_true_zero_section_force_paid_only_by_same_shift_first_jets
    (G : Cov2) (x : SpaceModel)
    (F : ∀ i,DifferentiableAt ℝ (actualGraphOuterSameStationaryFlux G i) (x,0))
    (D : DifferentiableAt ℝ (actualGraphOuterActualZeroFluxFactor G) x)
    (S : ∀ i,DifferentiableAt ℝ (actualGraphOuterActualZeroFluxShiftSlot G i) x) :
    -actualGraphOuterFixedXFluxDivergence (actualGraphOuterSameStationaryFlux G) (x,0)=
      ∑ i : Ix3,(graphDir (endUnitAxis i) (actualGraphOuterActualZeroFluxFactor G) x*
        actualGraphOuterActualZeroFluxShiftSlot G i x+
        actualGraphOuterActualZeroFluxFactor G x*
          graphDir (endUnitAxis i) (actualGraphOuterActualZeroFluxShiftSlot G i) x) := by
  let b := actualGraphOuterActualZeroFluxFactor G
  let c := actualGraphOuterActualZeroFluxShiftSlot G
  let E := (ContinuousLinearMap.id ℝ SpaceModel).prod (0:SpaceModel→L[ℝ]SpaceModel)
  have J : HasFDerivAt (fun y : SpaceModel=>(y,(0:SpaceModel))) E x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (c:=(0:SpaceModel)) x)
  have row (i : Ix3) :
      fderiv ℝ (actualGraphOuterSameStationaryFlux G i) (x,0) (endUnitAxis i,0)=
      -(graphDir (endUnitAxis i) b x*c i x+b x*graphDir (endUnitAxis i) (c i) x) := by
    have DJ := (F i).hasFDerivAt.comp x J
    have T : (actualGraphOuterSameStationaryFlux G i ∘ fun y=>(y,0))=(fun y=> -(b y*c i y)) :=
      funext (actualGraph_outer_native_zero_flux_has_only_same_shift_slots G i)
    rw [T] at DJ
    have D' := ((D.hasFDerivAt.mul (S i).hasFDerivAt).neg).fderiv
    have p := congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A (endUnitAxis i))
      (DJ.fderiv.symm.trans D')
    change fderiv ℝ (actualGraphOuterSameStationaryFlux G i) (x,0) (endUnitAxis i,0)=_ at p
    simp only [_root_.neg_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul] at p
    change _= -(b x*graphDir (endUnitAxis i) (c i) x+c i x*graphDir (endUnitAxis i) b x) at p
    rw [p]
    ring
  unfold actualGraphOuterFixedXFluxDivergence
  simp_rw [row,Finset.sum_neg_distrib,neg_neg]
  rfl

theorem actualGraph_outer_true_zero_section_force_scaled_absolute_bound
    (G : Cov2) (x : SpaceModel) (M δ : ℝ) (M₀ : 0≤M)
    (F : ∀ i,DifferentiableAt ℝ (actualGraphOuterSameStationaryFlux G i) (x,0))
    (D : DifferentiableAt ℝ (actualGraphOuterActualZeroFluxFactor G) x)
    (S : ∀ i,DifferentiableAt ℝ (actualGraphOuterActualZeroFluxShiftSlot G i) x)
    (Mval : |actualGraphOuterActualZeroFluxFactor G x|≤M)
    (Mder : ∀ i,|graphDir (endUnitAxis i) (actualGraphOuterActualZeroFluxFactor G) x|≤M)
    (δval : ∀ i,|actualGraphOuterActualZeroFluxShiftSlot G i x|≤δ)
    (δder : ∀ i,|graphDir (endUnitAxis i) (actualGraphOuterActualZeroFluxShiftSlot G i) x|≤δ) :
    |-actualGraphOuterFixedXFluxDivergence (actualGraphOuterSameStationaryFlux G) (x,0)|≤6*M*δ := by
  rw [actualGraph_outer_true_zero_section_force_paid_only_by_same_shift_first_jets G x F D S]
  let d := fun i=>graphDir (endUnitAxis i) (actualGraphOuterActualZeroFluxFactor G) x*
    actualGraphOuterActualZeroFluxShiftSlot G i x+
      actualGraphOuterActualZeroFluxFactor G x*
        graphDir (endUnitAxis i) (actualGraphOuterActualZeroFluxShiftSlot G i) x
  have K (i : Ix3) : |d i|≤2*M*δ := by
    calc
      _ ≤ |graphDir (endUnitAxis i) (actualGraphOuterActualZeroFluxFactor G) x| *
          |actualGraphOuterActualZeroFluxShiftSlot G i x|+
          |actualGraphOuterActualZeroFluxFactor G x| *
            |graphDir (endUnitAxis i) (actualGraphOuterActualZeroFluxShiftSlot G i) x| := by
        unfold d
        simpa only [abs_mul] using (abs_add_le
          (graphDir (endUnitAxis i) (actualGraphOuterActualZeroFluxFactor G) x*
            actualGraphOuterActualZeroFluxShiftSlot G i x)
          (actualGraphOuterActualZeroFluxFactor G x*
            graphDir (endUnitAxis i) (actualGraphOuterActualZeroFluxShiftSlot G i) x))
      _ ≤ _ := by
        have P := mul_le_mul (Mder i) (δval i) (abs_nonneg _) M₀
        have Q := mul_le_mul Mval (δder i) (abs_nonneg _) M₀
        linarith only [P,Q]
  change |∑ i : Ix3,d i|≤_
  calc
    _ ≤ ∑ i : Ix3,|d i| := by simpa only [←Real.norm_eq_abs] using
      (norm_sum_le (Finset.univ : Finset Ix3) d)
    _ ≤ ∑ _i : Ix3,2*M*δ := Finset.sum_le_sum (fun i _=>K i)
    _ = _ := by simp only [Fin.sum_univ_three]; ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_native_zero_flux_has_only_same_shift_slots
#print axioms EMClassification.Tod4.actualGraph_outer_true_zero_section_force_paid_only_by_same_shift_first_jets
#print axioms EMClassification.Tod4.actualGraph_outer_true_zero_section_force_scaled_absolute_bound
