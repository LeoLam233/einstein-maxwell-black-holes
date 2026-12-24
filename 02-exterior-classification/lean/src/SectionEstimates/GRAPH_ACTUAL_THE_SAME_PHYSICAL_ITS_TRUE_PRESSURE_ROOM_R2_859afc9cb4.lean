import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4
import integration_tod3.RestActualTimelikeCoefficientDomain

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section

theorem actualGraph_smooth_sum_of_native_coefficients_on_exact_room
    {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (O : Set X) (s : Finset I) (f : I→X→ℝ)
    (h : ∀ i∈s,ContDiffOn ℝ ∞ (f i) O) :
    ContDiffOn ℝ ∞ (fun x=>∑ i∈s,f i x) O := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)) (s:=O))
  | @insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j jS=>h j (Finset.mem_insert_of_mem jS)))

set_option maxHeartbeats 5800000 in
/-- All ambient components of the actual written extension
normal are smooth while its own pressure stays positive.
This supplies a true unit-normal extension for the native
divergence/induced-shape identity, without extending any
field across the zero-pressure boundary. -/
theorem actualGraph_the_written_same_normal_is_smooth_on_its_own_bare_positive_pressure_room
    (G : Cov2) (p : GraphSlopeField) (O : Set SpaceTimeModel)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)
    (pS : ∀ i,ContDiffOn ℝ ∞ (fun x=>p x i) O)
    (det : ∀ x∈O,(G x).det≠0)
    (P : ∀ x∈O,0<stationaryGraphPressure G p x) :
    ContDiffOn ℝ ∞ (stationaryGraphNormalCoord G p) O := by
  let Q := fun x=>(G x)⁻¹
  have QS (i j : Ix4) : ContDiffOn ℝ ∞ (fun x=>Q x i j) O :=
    actualMatrix_inverse_coefficient_contDiffOn O G gS det i j
  have first : ContDiffOn ℝ ∞ (fun x=>∑ i : Ix3,Q x 0 i.succ*p x i) O :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ _ (fun i _=>(QS 0 i.succ).mul (pS i))
  have second : ContDiffOn ℝ ∞ (fun x=>∑ i : Ix3,∑ j : Ix3,Q x i.succ j.succ*p x i*p x j) O :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ _ (fun i _=>
      actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ _ (fun j _=>((QS i.succ j.succ).mul (pS i)).mul (pS j)))
  have pressure : ContDiffOn ℝ ∞ (stationaryGraphPressure G p) O :=
    ((contDiffOn_const.sub (QS 0 0)).add (contDiffOn_const.mul first)).sub second
  have sqrtP : ContDiffOn ℝ ∞ (fun x=>Real.sqrt (stationaryGraphPressure G p x)) O :=
    pressure.sqrt (fun x X=>(P x X).ne')
  let V (x : SpaceTimeModel) (i : Ix4) :=
    ((∑ j : Ix3,Q x i j.succ*p x j)-Q x i 0)/Real.sqrt (stationaryGraphPressure G p x)
  have C : ContDiffOn ℝ ∞ V O := by
    apply contDiffOn_pi.mpr
    intro i
    have W : ContDiffOn ℝ ∞ (fun x=>∑ j : Ix3,Q x i j.succ*p x j) O :=
      actualGraph_smooth_sum_of_native_coefficients_on_exact_room O Finset.univ _ (fun j _=>(QS i j.succ).mul (pS j))
    exact (W.sub (QS i 0)).div sqrtP (fun x X=>Real.sqrt_ne_zero'.mpr (P x X))
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Ix4=>ℝ)).symm.toContinuousLinearMap
  change ContDiffOn ℝ ∞ (fun x=>L (V x)) O
  exact L.contDiff.contDiffOn.comp C (fun _ _=>mem_univ _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_smooth_sum_of_native_coefficients_on_exact_room
#print axioms EMClassification.Tod4.actualGraph_the_written_same_normal_is_smooth_on_its_own_bare_positive_pressure_room
