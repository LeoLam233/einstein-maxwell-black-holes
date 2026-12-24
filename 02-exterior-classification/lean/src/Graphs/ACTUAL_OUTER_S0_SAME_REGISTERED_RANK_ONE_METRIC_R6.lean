import TOD4_HORIZONTAL_ACTUAL_LIFT_R5
import integration_tod3.RestActualOriginalGraphAdaptedBlock

open Set Filter Function Matrix
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.SpinClifford EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Manifold
namespace EMClassification.Tod4
noncomputable section

/-- Only symmetry at the true selected point is used in the physical
horizontal metric formula. This variant does not require a Lorentz
extension of the coordinate matrix outside its actual open source. -/
theorem actualS0_true_horizontal_metric_pointwise
    (g : MetricField SpaceTimeModel) (x : SpaceTimeModel) (T U V : TVec x)
    (w : TVec x→L[ℝ]ℝ) (D f : ℝ)
    (D0 : D≠0) (q0 : 1-f≠0) (hf : g x T T= -f)
    (sym : ∀ a b,g x a b=g x b a) (wT : w T=1-D) :
    let E := fun Z=>originalHorizontalLift g x T w 1 D 1 (1-f) Z
    let P := actualRankLift x T w D
    D*g x (P (E U)) (P (E V)) =
      D*(g x U V-((2-f)/(1-f)^2)*(g x T U)*(g x T V)) := by
  dsimp only
  rw [actualRankLift_originalHorizontal g x T w 1 D 1 (1-f) U one_ne_zero D0 q0 wT,
    actualRankLift_originalHorizontal g x T w 1 D 1 (1-f) V one_ne_zero D0 q0 wT]
  simp only [one_div,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,hf,sym U T]
  apply congrArg (fun z : ℝ=>D*z)
  field_simp [q0]
  ring

theorem actualS0_native_stationary_metric_time_and_mixed_rows
    (f : ℝ) (γ : Matrix Ix3 Ix3 ℝ) (w : Ix3→ℝ) :
    normRestStationaryCovariant f γ w 0 0= -f ∧
      ∀ i : Ix3,normRestStationaryCovariant f γ w 0 i.succ= -f*w i := by
  refine ⟨?_,fun i=>?_⟩
  · simp [normRestStationaryCovariant,normRestStationaryShear,normRestStationaryDiagonal,
      Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Matrix.one_apply]
  · simp [normRestStationaryCovariant,normRestStationaryShear,normRestStationaryDiagonal,
      Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Matrix.one_apply]

/-- On the same actual graph of the original harmonic chart, the
reference h₀ and graph horizontal h are different tensors. This
definition uses the original time-shear metric followed by the
true prescribed horizontal spatial lift and the real registered
rank map before reading any spatial component. -/
def actualS0TrueHorizontalGraphMetric {O : Set SpaceTimeModel} (C : RestActualStationaryChart O)
    (v : SpaceModel→ℝ) (t : ℝ) (D : SpaceModel→ℝ)
    (w : SpaceModel→SpaceTimeModel→L[ℝ]ℝ) : SpatialCov2 := fun x i j=>
  let z := restTimeWrittenSlice t x
  let g : MetricField SpaceTimeModel := fun y=>chartB (restActualOriginalAdaptedMetric C v) y
  let f := restMassSameWrittenF C t x
  let K : TVec z := eAxis 0
  let E := fun U=>originalHorizontalLift g z K (w x) 1 (D x) 1 (1-f) U
  let A := actualRankLift z K (w x) (D x)
  D x*g z (A (E (eAxis i.succ))) (A (E (eAxis j.succ)))

/-- C30R L4485 with the actual original physical chart, same real
graph v and same physical horizontal metric; no outer asymptotic
or higher height estimate is required. -/
theorem actualS0_same_original_outer_horizontal_graph_rank_one
    {O : Set SpaceTimeModel} (C : RestActualStationaryChart O)
    (v : SpaceModel→ℝ) (t : ℝ) (D : SpaceModel→ℝ)
    (w : SpaceModel→SpaceTimeModel→L[ℝ]ℝ) (x : SpaceModel)
    (hv : DifferentiableAt ℝ v x)
    (S : ∀ s∈Set.uIcc t (t+v x),restTimeWrittenSlice s x∈O)
    (D0 : 0<D x) (wf : w x (eAxis 0)=1-D x)
    (f1 : restMassSameWrittenF C t x<1) :
    let f := restMassSameWrittenF C t x
    let γ := restMassSameWrittenGamma C t x
    let Λ := Real.sqrt (f/D x)
    let V := fun i=>Λ*(D x/(1-f))*restMassSamePhysicalGraphShift C t v x i
    ∀ i j,actualS0TrueHorizontalGraphMetric C v t D w x i j=γ i j/Λ^2-V i*V j := by
  intro f γ Λ V i j
  let z := restTimeWrittenSlice t x
  let G := restActualOriginalAdaptedMetric C v
  let g : MetricField SpaceTimeModel := fun y=>chartB G y
  let p := restMassSamePhysicalGraphShift C t v x
  let q := 1-f
  have Z : z∈O := S t left_mem_uIcc
  have F0 : 0<f := by
    change 0<restMassSameWrittenF C t x
    rw [rest_mass_same_written_f_is_Killing_norm]
    exact neg_pos.mpr (C.timelike z Z)
  have q0 : q≠0 := (sub_pos.mpr f1).ne'
  have Gwrite : G z=normRestStationaryCovariant f γ p :=
    rest_actual_original_adapted_metric_reads_one_shift C v t x hv S
  have shape : (G z).transpose=G z := by
    exact actual_coordinatePull_symmetric C.metric (restActualGraphTimeShear v) C.symmetric z
  have Bsym (u v : SpaceTimeModel) : chartB G z u v=chartB G z v u := by
    rw [chartB_eval,chartB_eval,Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>?_))
    have E := congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M a b) shape
    change G z b a=G z a b at E
    rw [E]
    ring
  have T := actualS0_native_stationary_metric_time_and_mixed_rows f γ p
  have F : g z (eAxis 0) (eAxis 0)= -f := by rw [show g z _ _=G z 0 0 from chartB_axes G z 0 0,Gwrite,T.1]
  have Fp (i : Ix3) : g z (eAxis 0) (eAxis i.succ)= -f*p i := by
    change chartB G z (eAxis 0) (eAxis i.succ)=_
    rw [chartB_axes,Gwrite,T.2]
  have Hg : g z (eAxis i.succ) (eAxis j.succ)=f⁻¹*γ i j-f*p i*p j := by
    change chartB G z (eAxis i.succ) (eAxis j.succ)=_
    rw [chartB_axes,Gwrite,rest_actual_original_graph_stationary_spatial_read]
  have Q := actualS0_true_horizontal_metric_pointwise g z (eAxis 0) (eAxis i.succ) (eAxis j.succ)
    (w x) (D x) f D0.ne' q0 F Bsym wf
  change actualS0TrueHorizontalGraphMetric C v t D w x i j=_
  rw [show actualS0TrueHorizontalGraphMetric C v t D w x i j=_ from Q,Hg,Fp,Fp]
  have L2 : Λ^2=f/D x := Real.sq_sqrt ((div_pos F0 D0).le)
  change D x*(f⁻¹*γ i j-f*p i*p j-((2-f)/(1-f)^2)*(-f*p i)*(-f*p j))=
    γ i j/Λ^2-(Λ*(D x/(1-f))*p i)*(Λ*(D x/(1-f))*p j)
  rw [show (Λ*(D x/(1-f))*p i)*(Λ*(D x/(1-f))*p j)=
      Λ^2*(D x/(1-f))^2*p i*p j by ring,L2]
  have q1 : 1-f≠0 := q0
  field_simp [D0.ne',F0.ne',q1]; ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS0_true_horizontal_metric_pointwise
#print axioms EMClassification.Tod4.actualS0_native_stationary_metric_time_and_mixed_rows
#print axioms EMClassification.Tod4.actualS0_same_original_outer_horizontal_graph_rank_one