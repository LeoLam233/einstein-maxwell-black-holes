import C30RTod5EachTemporalPhysicalEndpointPaysItsOwnADMInterpolationInputsR4

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def c30rTod5NativeTemporalEndSquaredLapse (G : Matrix Ix4 Ix4 ℝ) : ℝ := -((G⁻¹) 0 0)⁻¹

def c30rTod5NativeTemporalEndpointMixedSquaredLapse (G H : Matrix Ix4 Ix4 ℝ) (χ : ℝ) : ℝ :=
  (1-χ)*c30rTod5NativeTemporalEndSquaredLapse G+χ*c30rTod5NativeTemporalEndSquaredLapse H

def c30rTod5NativeTemporalEndpointMixedGram (G H : Matrix Ix4 Ix4 ℝ) (χ : ℝ) : Matrix Ix3 Ix3 ℝ :=
  (1-χ) • actualFillingAdaptedSpatialMetric G+χ • actualFillingAdaptedSpatialMetric H

def c30rTod5NativeTemporalEndpointMixedShift (G H : Matrix Ix4 Ix4 ℝ) (χ : ℝ) : Ix3→ℝ :=
  fun i=>(1-χ)*actualFillingReadOriginalADMShift G i+χ*actualFillingReadOriginalADMShift H i

def c30rTod5GenuineNativeTemporalCutoff (G H : Matrix Ix4 Ix4 ℝ) (χ : ℝ) : Matrix Ix4 Ix4 ℝ :=
  actualFillingADMShiftMatrix
    (c30rTod5ActualTimeSpatialBlock (-c30rTod5NativeTemporalEndpointMixedSquaredLapse G H χ)
      (c30rTod5NativeTemporalEndpointMixedGram G H χ))
    (c30rTod5NativeTemporalEndpointMixedShift G H χ) 1

/-- The smooth seed on a real unchanged-to-model annulus agrees
literally with each physical endpoint where the actual cutoff is
flat, and has one true temporal clock, independent of whether the
stationary column is timelike. Positivity is obtained by mixing the
ADM slots of the same two tensors, not by asserting convexity of
the full Lorentz matrices. It applies to both inner model types
and the genuine outer model. -/
theorem c30rTod5_native_physical_annular_switch_has_the_exact_two_endpoints_its_own_lorentz_frame_and_temporal_covector
    (G H : Matrix Ix4 Ix4 ℝ) (χ : ℝ) (χI : χ∈Icc (0:ℝ) 1)
    (Gu : IsUnit G.det) (Hu : IsUnit H.det) (GS : G.transpose=G) (HS : H.transpose=H)
    (GT : (G⁻¹) 0 0<0) (HT : (H⁻¹) 0 0<0)
    (J K : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Jg : ∀ a b,actualFillingPair4 G a b=graphMinkowskiPair (J a) (J b))
    (Kh : ∀ a b,actualFillingPair4 H a b=graphMinkowskiPair (K a) (K b)) :
    let F := c30rTod5GenuineNativeTemporalCutoff G H χ
    (χ=0→F=G) ∧ (χ=1→F=H) ∧ F.det<0 ∧ F.transpose=F ∧
      (F⁻¹) 0 0<0 ∧ ∃ P : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 F a b=graphMinkowskiPair (P a) (P b) := by
  intro F
  obtain ⟨Ga,Gh,Gp,Ge⟩ :=
    c30rTod5_the_actual_raw_temporal_tensor_recovers_its_own_squared_lapse_spatial_gram_and_shift_for_cutoff
      G Gu GS GT J Jg
  obtain ⟨Ha,Hh,Hp,He⟩ :=
    c30rTod5_the_actual_raw_temporal_tensor_recovers_its_own_squared_lapse_spatial_gram_and_shift_for_cutoff
      H Hu HS HT K Kh
  let a := c30rTod5NativeTemporalEndpointMixedSquaredLapse G H χ
  let h := c30rTod5NativeTemporalEndpointMixedGram G H χ
  let Z := c30rTod5NativeTemporalEndpointMixedShift G H χ
  have a0 : 0<a := by
    change 0<(1-χ)*(-((G⁻¹) 0 0)⁻¹)+χ*(-((H⁻¹) 0 0)⁻¹)
    rcases eq_or_lt_of_le χI.1 with χz|χp
    · rw [←χz,sub_zero,one_mul,zero_mul,add_zero]
      exact Ga
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr χI.2) Ga.le) (mul_pos χp Ha)
  have hS : h.transpose=h := by
    simp only [h,c30rTod5NativeTemporalEndpointMixedGram,Matrix.transpose_add,Matrix.transpose_smul,Gh,Hh]
  have hP (u : Ix3→ℝ) (U : u≠0) : 0<spinPhysicalQuadratic h u := by
    have mix : spinPhysicalQuadratic h u=
        (1-χ)*spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) u+
          χ*spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric H) u := by
      simp only [h,c30rTod5NativeTemporalEndpointMixedGram,spinPhysicalQuadratic,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [mix]
    rcases eq_or_lt_of_le χI.1 with χz|χp
    · rw [←χz,sub_zero,one_mul,zero_mul,add_zero]
      exact Gp u U
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr χI.2) (Gp u U).le) (mul_pos χp (Hp u U))
  obtain ⟨d,Y,C,P,PE⟩ :=
    c30rTod5_positive_ADM_collar_slots_supply_the_original_tensor_its_exact_Lorentz_frame a h Z 1 a0 hS hP
  refine ⟨?_,?_,d,Y,?_,P,PE⟩
  · intro χz
    change c30rTod5GenuineNativeTemporalCutoff G H χ=G
    rw [χz]
    have E : c30rTod5NativeTemporalEndpointMixedShift G H 0=actualFillingReadOriginalADMShift G := by
      funext i
      simp [c30rTod5NativeTemporalEndpointMixedShift]
    calc
      _ = actualFillingADMShiftMatrix
          (c30rTod5ActualTimeSpatialBlock (-(-((G⁻¹) 0 0)⁻¹)) (actualFillingAdaptedSpatialMetric G))
          (actualFillingReadOriginalADMShift G) 1 := by
        simp only [c30rTod5GenuineNativeTemporalCutoff,c30rTod5NativeTemporalEndpointMixedSquaredLapse,
          c30rTod5NativeTemporalEndpointMixedGram,E,c30rTod5NativeTemporalEndSquaredLapse,sub_zero,one_mul,
          zero_mul,add_zero,one_smul,zero_smul]
      _ = G := Ge.symm
  · intro χo
    change c30rTod5GenuineNativeTemporalCutoff G H χ=H
    rw [χo]
    have E : c30rTod5NativeTemporalEndpointMixedShift G H 1=actualFillingReadOriginalADMShift H := by
      funext i
      simp [c30rTod5NativeTemporalEndpointMixedShift]
    calc
      _ = actualFillingADMShiftMatrix
          (c30rTod5ActualTimeSpatialBlock (-(-((H⁻¹) 0 0)⁻¹)) (actualFillingAdaptedSpatialMetric H))
          (actualFillingReadOriginalADMShift H) 1 := by
        simp only [c30rTod5GenuineNativeTemporalCutoff,c30rTod5NativeTemporalEndpointMixedSquaredLapse,
          c30rTod5NativeTemporalEndpointMixedGram,E,c30rTod5NativeTemporalEndSquaredLapse,sub_self,zero_mul,
          one_mul,zero_add,one_smul,zero_smul]
      _ = H := He.symm
  · exact C.trans_lt (div_neg_of_neg_of_pos (by norm_num) a0)

/-- Joint smoothness retains every parameter/radial/angular derivative
of the true endpoint source fields and its actual radius cutoff. No
lapse square-root is taken to define the mixed written matrix. -/
theorem c30rTod5_the_same_true_end_switch_is_smooth_in_all_parameters_and_all_written_columns
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (G H : E→Matrix Ix4 Ix4 ℝ) (χ : E→ℝ)
    (χS : ContDiffOn ℝ ∞ χ U)
    (GS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) U)
    (HS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>H x i j) U)
    (GU : ∀ x∈U,(G x).det≠0) (HU : ∀ x∈U,(H x).det≠0)
    (GT : ∀ x∈U,((G x)⁻¹) 0 0<0) (HT : ∀ x∈U,((H x)⁻¹) 0 0<0) :
    ∀ i j,ContDiffOn ℝ ∞ (fun x=>c30rTod5GenuineNativeTemporalCutoff (G x) (H x) (χ x) i j) U := by
  obtain ⟨ga,gh,gz⟩ :=
    c30rTod5_native_temporal_end_lapse_square_spatial_gram_and_shift_are_smooth_from_the_same_metric U G GS GU GT
  obtain ⟨ha,hh,hz⟩ :=
    c30rTod5_native_temporal_end_lapse_square_spatial_gram_and_shift_are_smooth_from_the_same_metric U H HS HU HT
  have o : ContDiffOn ℝ ∞ (fun x=>1-χ x) U := contDiffOn_const.sub χS
  let A := fun x=>c30rTod5NativeTemporalEndpointMixedSquaredLapse (G x) (H x) (χ x)
  let h := fun x=>c30rTod5NativeTemporalEndpointMixedGram (G x) (H x) (χ x)
  let Z := fun x=>c30rTod5NativeTemporalEndpointMixedShift (G x) (H x) (χ x)
  have aS : ContDiffOn ℝ ∞ A U := (o.mul ga).add (χS.mul ha)
  have hS (i j : Ix3) : ContDiffOn ℝ ∞ (fun x=>h x i j) U := by
    simpa only [h,c30rTod5NativeTemporalEndpointMixedGram,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      using (o.mul (gh i j)).add (χS.mul (hh i j))
  have zS (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>Z x i) U := (o.mul (gz i)).add (χS.mul (hz i))
  let L := fun x=>c30rTod5ActualTimeSpatialBlock (-A x) (h x)
  let W := fun x=>actualFillingADMShear (Z x) 1
  have lS (i j : Ix4) : ContDiffOn ℝ ∞ (fun x=>L x i j) U := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact aS.neg
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hS _ _
  have zs (i : Ix4) : ContDiffOn ℝ ∞ (fun x=>actualFillingADMSpatialShift (Z x) i) U := by
    cases i using Fin.cases
    · exact contDiffOn_const
    · exact zS _
  have wS (i j : Ix4) : ContDiffOn ℝ ∞ (fun x=>W x i j) U := by
    simpa [W,actualFillingADMShear,actualRankA,rankTerm_slot] using
      (contDiffOn_const (c:=(1:Matrix Ix4 Ix4 ℝ) i j)).add
        ((zs i).mul (contDiffOn_const (c:=actualFillingADMTimeCovector j)))
  intro i j
  change ContDiffOn ℝ ∞ (fun x=>(1 • ((W x).transpose*L x*W x) : Matrix Ix4 Ix4 ℝ) i j) U
  simp only [one_smul,Matrix.mul_apply,Matrix.transpose_apply]
  apply ContDiffOn.sum
  intro k _
  exact (ContDiffOn.sum (fun l _=>(wS l i).mul (lS l k))).mul (wS k j)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_native_physical_annular_switch_has_the_exact_two_endpoints_its_own_lorentz_frame_and_temporal_covector
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_end_switch_is_smooth_in_all_parameters_and_all_written_columns
