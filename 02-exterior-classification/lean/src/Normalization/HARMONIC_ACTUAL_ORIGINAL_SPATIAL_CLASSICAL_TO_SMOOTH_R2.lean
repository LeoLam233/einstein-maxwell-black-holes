import TOD2_NORM_HARMONIC_ACTUAL_CUBE_SAME_DIVERGENCE_R6
import TOD2_NORM_HARMONIC_ACTUAL_DENSITY_FAR_ELLIPTICITY_R4

/-! The C² original scalar correction itself becomes smooth on
the physical open exterior. Local L² follows on one genuine
bounded chart from continuity, not an additional datum. -/
namespace EMClassification
open Set Filter MeasureTheory Metric TopologicalSpace Tod4
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinCompactness
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1550000 in
theorem norm_original_actual_harmonic_spatial_same_solution_smooth
    (O:Opens SpaceModel) (A:Ix3→Ix3→SpaceModel→ℝ) (f u:SpaceModel→ℝ)
    (C:∀i j,ContDiffOn ℝ ∞ (A i j) O)
    (sym:∀y∈O,∀i j,A i j y=A j i y)
    (ell:∀y∈O,∀v,(1/2:ℝ)*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (F:ContDiffOn ℝ ∞ f O) (U:ContDiff ℝ 2 u)
    (P:∀x∈O,(∑j:Ix3,graphDir (endUnitAxis j)
      (fun y=>∑i:Ix3,A j i y*graphDir (endUnitAxis i) u y) x)=f x) :
    ContDiffOn ℝ ∞ u O := by
  intro x X
  let L := actualSpaceCubeCL.symm
  let z := actualSpaceCubeCL x
  have xz : L z=x := actualSpaceCubeCL.symm_apply_apply x
  have E : IsOpen (L ⁻¹' (O:Set SpaceModel)) := O.isOpen.preimage L.continuous
  have Z : z∈L ⁻¹' (O:Set SpaceModel) := by change L z∈O; rwa [xz]
  obtain ⟨r,r0,rO⟩ := Metric.isOpen_iff.mp E z Z
  let Ω:Opens CubePoint := ⟨ball z r,isOpen_ball⟩
  have zΩ : z∈Ω := mem_ball_self r0
  have LM : MapsTo L Ω O := fun y Y=>rO Y
  let AC:=fun i j=>A i j ∘ L
  let fC:=f ∘ L
  let uC:=u ∘ L
  have AU (i j:Ix3) : ContDiffOn ℝ ∞ (AC i j) Ω :=
    (C i j).comp L.contDiff.contDiffOn LM
  have FU : ContDiffOn ℝ ∞ fC Ω := F.comp L.contDiff.contDiffOn LM
  have UC : ContDiff ℝ 2 uC := U.comp L.contDiff
  have S : cubeLebesgue (ball z r)<⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt ((isCompact_closedBall z r).measure_lt_top)
  have : IsFiniteMeasure (cubeLebesgue.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact S⟩
  obtain ⟨K,hK⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn UC.continuous.continuousOn
  have ML : MemLp uC 2 (cubeLebesgue.restrict Ω) :=
    MemLp.of_bound UC.continuous.aestronglyMeasurable K ((ae_restrict_mem Ω.isOpen.measurableSet).mono
      (fun y Y=>hK y (ball_subset_closedBall Y)))
  have Eqa (y:CubePoint) (Y:y∈Ω) :=
    norm_actual_harmonic_true_cube_divergence_reads_same_original A u y O (LM Y) C U.contDiffOn
  have Smooth := norm_actual_harmonic_C2_classical_cube_solution_is_same_smooth Ω z zΩ AC AU
    (fun y Y i j=>sym (L y) (LM Y) i j) (1/2) (by norm_num)
    (fun y Y v=>ell (L y) (LM Y) v) uC fC UC.contDiffOn FU ML
    (fun y Y=>(Eqa y Y).trans (P (L y) (LM Y)))
  have T := Smooth.comp x (actualSpaceCubeCL.contDiff.contDiffAt :
    ContDiffAt ℝ ∞ actualSpaceCubeCL x)
  have B : (fun y=>uC (actualSpaceCubeCL y))=u := by
    funext y
    change u (actualSpaceCubeCL.symm (actualSpaceCubeCL y))=u y
    rw [ContinuousLinearEquiv.symm_apply_apply]
  exact ((show ContDiffAt ℝ ∞ (fun y=>uC (actualSpaceCubeCL y)) x from T).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq B.symm)).contDiffWithinAt

end
end EMClassification
#print axioms EMClassification.norm_original_actual_harmonic_spatial_same_solution_smooth

