import C30RTod5OriginalADMCollarDeterminesItsOwnLorentzFrameR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_FILLED_STATIONARY_METRIC_ITSELF_PRODUCES_ITS_TRUE_STATIC_BASE_SHIFT_AND_EXACT_ADM_HOMOTOPY_R4

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

/-- A physical cutoff is allowed to mix lapse square, spatial Gram
and shift, not two unrelated matrix fields.  Read all three from
the actual raw temporal tensor, and recover that very tensor by
an exact, not asymptotic, equality.  No separate shift or Gram
can be supplied on the filling collar. -/
theorem c30rTod5_the_actual_raw_temporal_tensor_recovers_its_own_squared_lapse_spatial_gram_and_shift_for_cutoff
    (G : Matrix Ix4 Ix4 ℝ) (Gu : IsUnit G.det) (GS : G.transpose=G)
    (clock : (G⁻¹) 0 0<0)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Jg : ∀ u v,actualFillingPair4 G u v=graphMinkowskiPair (J u) (J v)) :
    let a := -((G⁻¹) 0 0)⁻¹
    let h := actualFillingAdaptedSpatialMetric G
    let Z := actualFillingReadOriginalADMShift G
    0<a ∧ h.transpose=h ∧
      (∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic h u) ∧
      G=actualFillingADMShiftMatrix (c30rTod5ActualTimeSpatialBlock (-a) h) Z 1 := by
  intro a h Z
  have c0 : (G⁻¹) 0 0≠0 := clock.ne
  have ap : 0<a := neg_pos.mpr (inv_lt_zero.mpr clock)
  have hS : h.transpose=h := by
    ext i j
    exact congrArg (fun K : R4=>K i.succ j.succ) GS
  have hp (u : Ix3→ℝ) (U : u≠0) : 0<spinPhysicalQuadratic h u := by
    let v : SpaceModel := WithLp.toLp 2 u
    have V : v≠0 := by
      intro E
      apply U
      funext i
      exact congrArg (fun q : SpaceModel=>q i) E
    have price := actualFilling_adapted_spatial_positive_from_same_Lorentz_conormal
      G Gu (neg_pos.mpr clock) J J.injective (map_zero J) Jg v V
    unfold spinPhysicalQuadratic
    change 0<(∑ i : Ix3,∑ j : Ix3,h i j*u j*u i) at price
    convert price using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  let D := actualFillingADMShiftMatrix G Z (-1)
  have Dm := actualFilling_shift_same_true_density_and_inverse_time_slot G Z (-1) Gu
  have Du : IsUnit D.det := Dm.1.symm ▸ Gu
  have DS : D.transpose=D := by
    unfold D actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,GS,Matrix.mul_assoc]
  have inv₀ : (D⁻¹) 0 0=(G⁻¹) 0 0 := by
    simpa only [actualFillingADMSpatialShift,Fin.cases_zero,zero_mul,mul_zero,add_zero,sub_zero] using Dm.2 0 0
  have invi (i : Ix3) : (D⁻¹) i.succ 0=0 := by
    rw [Dm.2]
    simp only [actualFillingADMSpatialShift,Fin.cases_zero,Fin.cases_succ,zero_mul,mul_zero,add_zero,sub_zero]
    change (G⁻¹) i.succ 0-(-1)*((-((G⁻¹) i.succ 0)/(G⁻¹) 0 0)*((G⁻¹) 0 0))=0
    field_simp [c0] <;> ring
  have Dcol (i : Ix4) : D i 0*(G⁻¹) 0 0=(1:Matrix Ix4 Ix4 ℝ) i 0 := by
    have eq := congrArg (fun K : R4=>K i 0) (Matrix.mul_nonsing_inv D Du)
    change (∑ j : Ix4,D i j*(D⁻¹) j 0)=(1:Matrix Ix4 Ix4 ℝ) i 0 at eq
    rw [Fin.sum_univ_succ,inv₀] at eq
    simpa only [invi,mul_zero,Finset.sum_const_zero,add_zero] using eq
  have D00 : D 0 0= -a := by
    have P : D 0 0*(G⁻¹) 0 0=1 := by simpa only [Matrix.one_apply,ite_true] using Dcol 0
    change D 0 0=-(-((G⁻¹) 0 0)⁻¹)
    rw [neg_neg,inv_eq_one_div]
    exact (eq_div_iff c0).mpr P
  have Di (i : Ix3) : D i.succ 0=0 := by
    have P := Dcol i.succ
    rw [Matrix.one_apply,if_neg (Fin.succ_ne_zero i)] at P
    exact (mul_eq_zero.mp P).resolve_right c0
  have Dj (i : Ix3) : D 0 i.succ=0 :=
    (congrArg (fun K : R4=>K i.succ 0) DS).trans (Di i)
  let W := actualFillingADMShear Z (-1)
  have Dpair : D=W.transpose*G*W := by
    unfold D W actualFillingADMShear actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul]
  have Wij (i : Ix4) (j : Ix3) : W i j.succ=if i=j.succ then 1 else 0 := by
    simp only [W,actualFillingADMShear,actualRankA,Matrix.add_apply,rankTerm_slot,
      actualFillingADMTimeCovector,Fin.cases_succ,zero_div,mul_zero,add_zero,Matrix.one_apply]
  have DSpa (i j : Ix3) : D i.succ j.succ=h i j := by
    have left (k : Ix4) : (W.transpose*G) i.succ k=G i.succ k := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply,Wij,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [Dpair,Matrix.mul_apply]
    simp only [left,Wij,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] <;> rfl
  have diag : D=c30rTod5ActualTimeSpatialBlock (-a) h := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact D00
    · exact Dj _
    · exact Di _
    · exact DSpa _ _
  refine ⟨ap,hS,hp,?_⟩
  rw [←diag]
  change G=actualFillingADMShiftMatrix (actualFillingADMShiftMatrix G Z (-1)) Z 1
  rw [actualFilling_true_original_ADM_shear_changes_only_the_same_shift_parameter,neg_add_cancel]
  have z : rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0 := by
    ext i j
    simp only [rankTerm_slot,zero_mul,Matrix.zero_apply]
  simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zero_mul,one_smul,div_one,z,
    add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

/-- The same actual varying matrix pays regularity of the three
interpolation inputs on its own parameter/collar region.  This
does not rely on picking a smooth orthonormal frame. -/
theorem c30rTod5_native_temporal_end_lapse_square_spatial_gram_and_shift_are_smooth_from_the_same_metric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (G : E→Matrix Ix4 Ix4 ℝ)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) U)
    (nonsing : ∀ x∈U,(G x).det≠0) (time : ∀ x∈U,((G x)⁻¹) 0 0<0) :
    ContDiffOn ℝ ∞ (fun x=>-(((G x)⁻¹) 0 0)⁻¹) U ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun x=>actualFillingAdaptedSpatialMetric (G x) i j) U) ∧
    ∀ i,ContDiffOn ℝ ∞ (fun x=>actualFillingReadOriginalADMShift (G x) i) U := by
  have inv (i j : Ix4) := actualMatrix_inverse_coefficient_contDiffOn U G smooth nonsing i j
  have t (x : E) (X : x∈U) : ((G x)⁻¹) 0 0≠0 := (time x X).ne
  refine ⟨((inv 0 0).inv t).neg,fun i j=>smooth i.succ j.succ,?_⟩
  intro i
  exact (inv i.succ 0).neg.div (inv 0 0) t

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_raw_temporal_tensor_recovers_its_own_squared_lapse_spatial_gram_and_shift_for_cutoff
#print axioms EMClassification.Tod4.c30rTod5_native_temporal_end_lapse_square_spatial_gram_and_shift_are_smooth_from_the_same_metric
