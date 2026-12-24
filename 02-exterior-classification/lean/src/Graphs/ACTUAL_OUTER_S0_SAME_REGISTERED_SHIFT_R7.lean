import TOD4_GRAPH_ACTUAL_OUTER_S0_SAME_REGISTERED_RANK_ONE_METRIC_R6

open Set Filter Function Matrix
open EMClassification.Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
namespace EMClassification.Tod4
noncomputable section

/-- The covariant shift is the genuine mixed slot between the
original registered stationary generator and the prescribed
horizontal lift. At s=0 it is independent of the primitive. -/
theorem actualS0_same_physical_mixed_registered_slot
    (g : MetricField SpaceTimeModel) (x : SpaceTimeModel) (T U : TVec x)
    (w : TVec x→L[ℝ]ℝ) (D f : ℝ) (D0 : D≠0) (q0 : 1-f≠0)
    (F : g x T T= -f) (wT : w T=1-D) :
    let A := actualRankLift x T w D
    let U' := originalHorizontalLift g x T w 1 D 1 (1-f) U
    D*g x (A T) (A U')=g x T U/(1-f) ∧
    D*g x (A T) (A T)= -f/D := by
  dsimp only
  have T' : actualRankLift x T w D T=D⁻¹ • T := by
    simpa only [one_smul,one_div] using actualRankLift_originalStationary x T w D 1 D0 wT
  rw [T',actualRankLift_originalHorizontal g x T w 1 D 1 (1-f) U one_ne_zero D0 q0 wT]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,map_sub,F]
  constructor
  · field_simp [D0,q0]
    ring
  · field_simp [D0]

theorem actualS0_native_cartesian_horizontal_shift_and_Killing_norm
    {O : Set SpaceTimeModel} (C : RestActualStationaryChart O)
    (v : SpaceModel→ℝ) (t : ℝ) (D : SpaceModel→ℝ)
    (w : SpaceModel→SpaceTimeModel→L[ℝ]ℝ) (x : SpaceModel)
    (hv : DifferentiableAt ℝ v x)
    (S : ∀ s∈Set.uIcc t (t+v x),restTimeWrittenSlice s x∈O)
    (D0 : 0<D x) (wf : w x (eAxis 0)=1-D x)
    (f1 : restMassSameWrittenF C t x<1) (i : Ix3) :
    let z := restTimeWrittenSlice t x
    let g : MetricField SpaceTimeModel := fun y=>chartB (restActualOriginalAdaptedMetric C v) y
    let f := restMassSameWrittenF C t x
    let K : TVec z := eAxis 0
    let E := originalHorizontalLift g z K (w x) 1 (D x) 1 (1-f) (eAxis i.succ)
    let P := actualRankLift z K (w x) (D x)
    let Λ := Real.sqrt (f/D x)
    let V := Λ*(D x/(1-f))*restMassSamePhysicalGraphShift C t v x i
    D x*g z (P K) (P E)= -Λ*V ∧ D x*g z (P K) (P K)= -Λ^2 := by
  intro z g f K E P Λ V
  let γ := restMassSameWrittenGamma C t x
  let p := restMassSamePhysicalGraphShift C t v x
  let G := restActualOriginalAdaptedMetric C v
  have Z : z∈O := S t left_mem_uIcc
  have F0 : 0<f := by
    change 0<restMassSameWrittenF C t x
    rw [rest_mass_same_written_f_is_Killing_norm]
    exact neg_pos.mpr (C.timelike z Z)
  have q0 : 1-f≠0 := (sub_pos.mpr f1).ne'
  have Gwrite : G z=normRestStationaryCovariant f γ p :=
    rest_actual_original_adapted_metric_reads_one_shift C v t x hv S
  obtain ⟨F,FP⟩ := actualS0_native_stationary_metric_time_and_mixed_rows f γ p
  have B : g z K K= -f := by
    change chartB G z (eAxis 0) (eAxis 0)=_
    rw [chartB_axes,Gwrite,F]
  have Bi : g z K (eAxis i.succ)= -f*p i := by
    change chartB G z (eAxis 0) (eAxis i.succ)=_
    rw [chartB_axes,Gwrite,FP]
  have M := actualS0_same_physical_mixed_registered_slot g z K (eAxis i.succ) (w x)
    (D x) f D0.ne' q0 B wf
  have L2 : Λ^2=f/D x := Real.sq_sqrt ((div_pos F0 D0).le)
  refine ⟨?_,?_⟩
  swap
  · calc
      D x*g z (P K) (P K)=(-f)/D x := M.2
      _ = -Λ^2 := by rw [L2,neg_div]
  change D x*g z (P K) (P E)= -Λ*(Λ*(D x/(1-f))*p i)
  rw [show -Λ*(Λ*(D x/(1-f))*p i)= -(Λ^2)*(D x/(1-f))*p i by ring,L2]
  rw [show D x*g z (P K) (P E)=g z K (eAxis i.succ)/(1-f) from M.1,Bi]
  field_simp [D0.ne',q0]

theorem actualS0_true_horizontal_shift_vector_from_covariant_rank_one
    (h G : Matrix Ix3 Ix3 ℝ) (V v X : Ix3→ℝ) (Λ w : ℝ)
    (h0 : IsUnit h.det) (raise : G *ᵥ v=V)
    (metric : ∀ i j,h i j=G i j-V i*V j)
    (shiftCov : h *ᵥ X=(-Λ) • V) (pressure : (1-V ⬝ᵥ v)*w^2=1) :
    X=(-(Λ*w^2)) • v := by
  have M : h *ᵥ v=(1-V ⬝ᵥ v) • V := by
    funext i
    change (∑ j,h i j*v j)=(1-V ⬝ᵥ v)*V i
    simp only [metric,sub_mul,Finset.sum_sub_distrib]
    have A : (∑ j,G i j*v j)=V i := congrFun raise i
    rw [A]
    simp only [dotProduct,Fin.sum_univ_three]
    ring
  apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr h0)
  rw [shiftCov,Matrix.mulVec_smul,M,smul_smul]
  have Q : (-(Λ*w^2))*(1-V ⬝ᵥ v) = -Λ := by
    calc
      _ = -Λ*((1-V ⬝ᵥ v)*w^2) := by ring
      _ = _ := by rw [pressure,mul_one]
  rw [Q]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS0_same_physical_mixed_registered_slot
#print axioms EMClassification.Tod4.actualS0_native_cartesian_horizontal_shift_and_Killing_norm
#print axioms EMClassification.Tod4.actualS0_true_horizontal_shift_vector_from_covariant_rank_one