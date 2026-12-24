import C30RTod5JointPhysicalADMAtlas
import C30RLead14NativeFiniteOldPriceR2
import C30RLead14CompactWeightedR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank
    {X I : Type*} [TopologicalSpace X] [Fintype I]
    (K O : Set X) (Kc : IsCompact K) (KO : K⊆O)
    (f : I→X→ℝ) (F : ∀ i,ContinuousOn (f i) O) :
    ∃ a : ℝ,0≤a ∧ ∀ i z,z∈K→|f i z|≤a := by
  classical
  by_cases N : K.Nonempty
  · have E (i : I) : ∃ a : ℝ,0≤a ∧ ∀ z∈K,|f i z|≤a := by
      obtain ⟨p,PK,H⟩ := Kc.exists_isMaxOn N ((F i).mono KO).abs
      exact ⟨|f i p|,abs_nonneg _,fun z Z=>H Z⟩
    choose b b0 hb using E
    refine ⟨∑ i : I,b i,Finset.sum_nonneg (fun i _=>b0 i),?_⟩
    intro i z Z
    exact (hb i z Z).trans (Finset.single_le_sum (fun j _=>b0 j) (Finset.mem_univ i))
  · exact ⟨0,le_rfl,fun _ z Z=>(N ⟨z,Z⟩).elim⟩

private theorem c30rTod5_joint_spatial_derivative_is_the_same_written_parameter_fibre
    (F : (ℝ×SpaceTimeModel)→ℝ) (O : Set (ℝ×SpaceTimeModel)) (Oo : IsOpen O)
    (S : ContDiffOn ℝ ∞ F O) (v : SpaceTimeModel) :
    ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>
      normActualOrdinaryPartial (fun x=>F (z.1,x)) v z.2) O := by
  have d : ContDiffOn ℝ ∞ (fderiv ℝ F) O := S.fderiv_of_isOpen Oo (m:=∞) (by simp)
  refine (d.clm_apply (contDiffOn_const (c:=((0,v):ℝ×SpaceTimeModel)))).congr ?_
  intro z Z
  let j : SpaceTimeModel→ℝ×SpaceTimeModel := fun x=>(z.1,x)
  have J : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ SpaceTimeModel) z.2 :=
    (hasFDerivAt_const (c:=z.1) z.2).prodMk (hasFDerivAt_id z.2)
  have D := ((S.contDiffAt (Oo.mem_nhds Z)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (F∘j) z.2 v=(fderiv ℝ F z) (0,v)
  exact congrArg (fun A : SpaceTimeModel→L[ℝ]ℝ=>A v) (D.comp z.2 J).fderiv

private theorem c30rTod5_linear_real_time_read_has_constant_covector (i : Ix4) :
    (fun p : SpaceTimeModel=>graphActualClockCovector (axisRead 0) p i) =
      fun _=>if (0:Ix4)=i then 1 else 0 := by
  funext p
  unfold graphActualClockCovector chartPartial
  rw [ContinuousLinearMap.fderiv]
  rfl

/-- The reserve used in the original weighted angle maximum is obtained
on any compact buffered part of the actual joint stationary space-time
family. It is estimated before there is any graph. The zeroes in the
clock's higher jets are the literal derivatives of its physical chart
coordinate, not bounds on a replacement lapse or graph. -/
theorem c30rTod5_the_genuine_buffered_joint_temporal_metric_pays_the_full_old_angle_reserve
    (G : ℝ→Cov2) (O K : Set (ℝ×SpaceTimeModel)) (Oo : IsOpen O)
    (Kc : IsCompact K) (KO : K⊆O)
    (S : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) O)
    (D : ∀ z∈O,IsUnit (G z.1 z.2).det)
    (Tem : ∀ z∈O,(G z.1 z.2)⁻¹ 0 0<0) :
    ∃ a b L : ℝ,0≤a∧0≤b∧0<L ∧
      ∀ z∈K,C30RLead14OriginalWeightedReserve (G z.1) (axisRead 0) z.2 a b 1 L := by
  let GJ : (ℝ×SpaceTimeModel)→Matrix Ix4 Ix4 ℝ := fun z=>G z.1 z.2
  let r := fun z : ℝ×SpaceTimeModel=> -(GJ z)⁻¹ 0 0
  have I (i j : Ix4) : ContinuousOn (fun z=>(GJ z)⁻¹ i j) O :=
    (actualMatrix_inverse_coefficient_contDiffOn O GJ S (fun z Z=>(D z Z).ne_zero) i j).continuousOn
  have rC : ContinuousOn r O := (I 0 0).neg
  have r0 (z : ℝ×SpaceTimeModel) (Z : z∈O) : 0<r z := neg_pos.mpr (Tem z Z)
  have A (i j a : Ix4) : ContDiffOn ℝ ∞
      (fun z : ℝ×SpaceTimeModel=>graphMetricD (G z.1) z.2 (eAxis a) i j) O :=
    c30rTod5_joint_spatial_derivative_is_the_same_written_parameter_fibre
      (fun z=>G z.1 z.2 i j) O Oo (S i j) (eAxis a)
  have B (i j a b : Ix4) : ContDiffOn ℝ ∞
      (fun z : ℝ×SpaceTimeModel=>graphMetricDD (G z.1) z.2 (eAxis a) (eAxis b) i j) O :=
    c30rTod5_joint_spatial_derivative_is_the_same_written_parameter_fibre
      (fun z=>graphMetricD (G z.1) z.2 (eAxis a) i j) O Oo (A i j a) (eAxis b)
  obtain ⟨a0,a0p,Va⟩ := c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank
      K O Kc KO (fun (k : Ix4×Ix4) z=>GJ z k.1 k.2)
      (fun k=>(S k.1 k.2).continuousOn)
  obtain ⟨a1,a1p,Vb⟩ := c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank
      K O Kc KO (fun (k : Ix4×Ix4×Ix4) z=>graphMetricD (G z.1) z.2 (eAxis k.2.2) k.1 k.2.1)
      (fun k=>(A k.1 k.2.1 k.2.2).continuousOn)
  obtain ⟨a2,a2p,Vc⟩ := c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank
      K O Kc KO (fun (k : Ix4×Ix4×Ix4×Ix4) z=>
        graphMetricDD (G z.1) z.2 (eAxis k.2.2.1) (eAxis k.2.2.2) k.1 k.2.1)
      (fun k=>(B k.1 k.2.1 k.2.2.1 k.2.2.2).continuousOn)
  obtain ⟨b,b0,Bi⟩ := c30rTod5_joint_future_clock_box_has_one_bound_for_each_finite_bank
      K O Kc KO (fun (k : Ix4×Ix4) z=>(GJ z)⁻¹ k.1 k.2) (fun k=>I k.1 k.2)
  obtain ⟨L,L0,Low⟩ : ∃ L : ℝ,0<L∧∀ z∈K,L≤r z := by
    by_cases N : K.Nonempty
    · obtain ⟨p,PK,H⟩ := Kc.exists_isMinOn N (rC.mono KO)
      exact ⟨r p,r0 p (KO PK),fun z Z=>H Z⟩
    · exact ⟨1,zero_lt_one,fun z Z=>(N ⟨z,Z⟩).elim⟩
  refine ⟨a0+a1+a2,b,L,by positivity,b0,L0,?_⟩
  intro z Z
  refine ⟨by positivity,b0,zero_le_one,L0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [c30rLead14_written_time_axis_square_is_the_true_inverse_slot]
    exact Low z Z
  · intro i j
    exact (Va (i,j) z Z).trans (by linarith only [a1p,a2p])
  · exact fun i j=>Bi (i,j) z Z
  · intro i v j
    exact (Vb (v,j,i) z Z).trans (by linarith only [a0p,a2p])
  · intro i l v j
    exact (Vc (v,j,i,l) z Z).trans (by linarith only [a0p,a1p])
  · intro i
    rw [show graphActualClockCovector (axisRead 0) z.2 i=(if (0:Ix4)=i then 1 else 0) from
      congrFun (c30rTod5_linear_real_time_read_has_constant_covector i) z.2]
    split <;> norm_num
  · intro i v
    rw [c30rTod5_linear_real_time_read_has_constant_covector i]
    simp [normActualOrdinaryPartial]
  · intro i v w
    rw [c30rTod5_linear_real_time_read_has_constant_covector i]
    have Z0 : normActualOrdinaryPartial (fun _ : SpaceTimeModel=>if (0:Ix4)=i then 1 else 0)
        (eAxis v) = (fun _=>0) := by
      funext x
      simp [normActualOrdinaryPartial]
    rw [Z0]
    simp [normActualOrdinaryPartial]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_genuine_buffered_joint_temporal_metric_pays_the_full_old_angle_reserve
