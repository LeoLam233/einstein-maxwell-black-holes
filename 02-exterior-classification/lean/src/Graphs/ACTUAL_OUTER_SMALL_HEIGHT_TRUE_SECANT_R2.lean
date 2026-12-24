import TOD4_GRAPH_CHORD_LINEARIZATION_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_CHORD_AVERAGE_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CLASSICAL_DRIFT_EXACT_R2

/-! In the actual stationary graph equation, subtracting
the zero-section residual linearizes in exactly the same spatial
height. The matrix is the integral of the physical derivative along
the zero-to-Dw slope chord, not a new coefficient chosen after solving. -/
namespace EMClassification.Tod4
open Set Function MeasureTheory Metric Matrix
open scoped Topology BigOperators ContDiff Interval
noncomputable section

def actualGraphOuterSlopeSecantMatrix
    (F : Ix3→SpaceModel×SpaceModel→ℝ) (p : SpaceModel→SpaceModel)
    (x : SpaceModel) (i j : Ix3) : ℝ :=
  ∫ s in (0:ℝ)..1,fderiv ℝ (F i) (x,s • p x) (0,endUnitAxis j)

theorem actualGraph_outer_actual_slope_secant_reads_flux_difference
    (F : Ix3→SpaceModel×SpaceModel→ℝ) (p : SpaceModel→SpaceModel)
    (O : Set (SpaceModel×SpaceModel)) (Oo : IsOpen O)
    (FC : ∀ i,ContDiffOn ℝ 1 (F i) O)
    (x : SpaceModel) (J : ∀ s∈Icc (0:ℝ) 1,(x,s • p x)∈O)
    (i : Ix3) :
    F i (x,p x)-F i (x,0)=∑ j : Ix3,actualGraphOuterSlopeSecantMatrix F p x i j*p x j := by
  let C := fun s : ℝ=>(x,s • p x)
  have c : Continuous C := continuous_const.prodMk (continuous_id.smul continuous_const)
  have D : ContinuousOn (fun s=>fderiv ℝ (F i) (C s)) (Icc (0:ℝ) 1) :=
    (((FC i).fderiv_of_isOpen Oo (m:=0) (by norm_num)).continuousOn).comp c.continuousOn J
  have I (v : SpaceModel×SpaceModel) :
      IntervalIntegrable (fun s=>fderiv ℝ (F i) (C s) v) volume 0 1 :=
    (D.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have E (s : ℝ) : stationaryJetChord x (0:SpaceModel) 0 (p x) 1 s=C s := by
    unfold stationaryJetChord C
    ext <;> simp
  have K := actualStationaryJetChord_difference (F i) x (0:SpaceModel) 0 (p x) 1 one_ne_zero
    (fun s S=>by rw [E]; exact ((FC i).contDiffAt (Oo.mem_nhds (J s S))).differentiableAt one_ne_zero)
    (by simpa only [E] using I (0,p x))
  have R : F i (x,p x)-F i (x,0)=∫ s in (0:ℝ)..1,fderiv ℝ (F i) (C s) (0,p x) := by
    simpa only [one_smul,add_zero,zero_add,div_one,stationaryJetAveragedDerivative,E] using K
  have V : (0,p x)=(∑ j : Ix3,p x j • ((0:SpaceModel),endUnitAxis j)) := by
    let L : SpaceModel→ₗ[ℝ]SpaceModel×SpaceModel := LinearMap.inr ℝ SpaceModel SpaceModel
    change L (p x)=_
    calc
      _=L (∑ j : Ix3,p x j • endUnitAxis j) :=
        congrArg L (sum_smul_endUnitAxis (p x)).symm
      _=_ := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun j _=>L.map_smul (p x j) (endUnitAxis j))
  rw [R]
  calc
    _ = ∫ s in (0:ℝ)..1,∑ j : Ix3,p x j*fderiv ℝ (F i) (C s) ((0:SpaceModel),endUnitAxis j) := by
      apply intervalIntegral.integral_congr
      intro s _
      change fderiv ℝ (F i) (C s) (0,p x)=_
      rw [V,map_sum]
      simp only [map_smul,smul_eq_mul]
    _ = _ := by
      let a := fun (j : Ix3) s=>p x j*fderiv ℝ (F i) (C s) ((0:SpaceModel),endUnitAxis j)
      have aI (j : Ix3) : IntervalIntegrable (a j) volume 0 1 :=
        (I (0,endUnitAxis j)).const_mul _
      change (∫ s in (0:ℝ)..1,∑ j : Ix3,a j s)=_
      simp only [Fin.sum_univ_three]
      rw [intervalIntegral.integral_add ((aI 0).add (aI 1)) (aI 2),
        intervalIntegral.integral_add (aI 0) (aI 1)]
      simp only [a,intervalIntegral.integral_const_mul,actualGraphOuterSlopeSecantMatrix,C]
      ring

theorem actualGraph_outer_slope_secant_uses_original_height_axes
    (F : Ix3→SpaceModel×SpaceModel→ℝ) (u : SpaceModel→ℝ)
    (O : Set (SpaceModel×SpaceModel)) (Oo : IsOpen O)
    (FC : ∀ i,ContDiffOn ℝ 1 (F i) O)
    (x : SpaceModel)
    (J : ∀ s∈Icc (0:ℝ) 1,(x,s • actualGraphSpatialLiftSlope u x)∈O)
    (i : Ix3) :
    F i (x,actualGraphSpatialLiftSlope u x)-F i (x,0)=
      ∑ j : Ix3,actualGraphOuterSlopeSecantMatrix F (actualGraphSpatialLiftSlope u) x i j*
        graphDir (endUnitAxis j) u x := by
  rw [actualGraph_outer_actual_slope_secant_reads_flux_difference F _ O Oo FC x J i]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change (horizonWrittenDualVector (fderiv ℝ u x)) j=fderiv ℝ u x (endUnitAxis j)
  rw [endUnitAxis_basis]
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_actual_slope_secant_reads_flux_difference
#print axioms EMClassification.Tod4.actualGraph_outer_slope_secant_uses_original_height_axes