import TOD2_NORM_HARMONIC_ACTUAL_PHYSICAL_REST_FOUR_SMOOTH_WAVES_R2
import TOD2_NORM_HARMONIC_ACTUAL_TRUE_ORIENTED_WHOLE_SHEAR_PRODUCER_R3
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_FIELD_RESTRICTION

/-! Starting from one original smooth stationary physical rest
chart with two relative metric jets, construct the actual harmonic
rest chart carrying the same Einstein–Maxwell fields and potentials
on an entire cofinal physical tail. -/
namespace EMClassification
open Set Filter Metric Function Tod4
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.ChartCovariance
open scoped ContDiff Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 2500000 in
theorem norm_actual_original_smooth_preharmonic_rest_produces_same_harmonic_chart_with_global_inverse
    (G:SpaceModel→Matrix Ix4 Ix4 ℝ) (R₀ β δ α:ℝ)
    (δ0:0<δ) (δ1:δ<1) (βδ:δ<β) (α0:0<α) (α1:α<1)
    (P₀:RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates R₀))
    (S:∀i j:Ix4,ContDiffOn ℝ ∞ (fun y=>G y i j) {x:SpaceModel|R₀<‖x‖})
    (W:∀i j:Ix4,∃A≥0,NormActualRelativeEndTwoJet (fun y=>G y i j) (originalRestFlatMetric i j)
      {x:SpaceModel|R₀<‖x‖} β A)
    (same:∀z:SpaceTimeModel,R₀<‖normOriginalRestDensitySpatialCL z‖→
      P₀.g z=G (normOriginalRestDensitySpatialCL z)) :
    ∃ R>R₀,∃c:ℝ,∃V:Set SpaceTimeModel,∃u:Ix4→SpaceModel→ℝ,∃η>0,
      η*normActualRestWholeShearBudget<1 ∧
      (∀i:Ix4,ContDiff ℝ 2 (u i) ∧ u i 0=0 ∧
        (∀j:Ix3,NormHarmonicSourcePrice δ α η (graphDir (endUnitAxis j) (u i))) ∧
        ∀j l:Ix3,NormHarmonicSourcePrice (1+δ) α η
          (graphDir (endUnitAxis j) (graphDir (endUnitAxis l) (u i)))) ∧
      normActualRestPhysicalFarCoordinates c⊆V ∧
      ∃ J:SpaceTimeModel→SpaceTimeModel,
        (∀ z:SpaceTimeModel, normActualRestWholeHarmonicCoordinates u (J z)=z) ∧
        (∀ z:SpaceTimeModel, J (normActualRestWholeHarmonicCoordinates u z)=z) ∧
        (∀ z:SpaceTimeModel,∀s:ℝ,J (z+s • eAxis 0)=J z+s • eAxis 0) ∧
        (∀ z:SpaceTimeModel, normOriginalRestDensitySpatialCL (J z)+
          normOriginalRestHarmonicSpatialDisplacement u (normOriginalRestDensitySpatialCL (J z))=
            normOriginalRestDensitySpatialCL z) ∧
      ∃ P:RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates R),
        P.g=P₀.g ∧ P.F=P₀.F ∧ P.a=P₀.a ∧ P.b=P₀.b ∧ P.σ=P₀.σ ∧
        ∃ A:RestActualSolvedHarmonicShear P V,
          A.coordinates=normActualRestWholeHarmonicCoordinates u ∧ A.inverseChart=J ∧
          A.toPhysicalChart.metric=actualCoordinatePull J P₀.g ∧
          A.toPhysicalChart.faraday=actualCoordinatePull J P₀.F ∧
          A.toPhysicalChart.electric=P₀.a ∘ J ∧ A.toPhysicalChart.magnetic=P₀.b ∘ J ∧
          A.toPhysicalChart.orientation=P₀.σ := by
  let B:=max normActualRestWholeShearBudget normOriginalRestShearBudget
  have B0 : 0≤B := norm_actual_rest_whole_shear_budget_nonneg.trans (le_max_left _ _)
  let η:=1/(2*(1+B))
  have D0 : 0<2*(1+B) := by positivity
  have η0 : 0<η := div_pos zero_lt_one D0
  have ηB : η*B<1 := by
    unfold η
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_lt_one D0).2 (by linarith only [B0])
  have Qp : η*normActualRestWholeShearBudget<1 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) η0.le).trans_lt ηB
  have Pp : η*normOriginalRestShearBudget<1 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) η0.le).trans_lt ηB
  let q:ℝ≥0 := ⟨η*normActualRestWholeShearBudget,mul_nonneg η0.le norm_actual_rest_whole_shear_budget_nonneg⟩
  let p:ℝ≥0 := ⟨η*normOriginalRestShearBudget,mul_nonneg η0.le norm_original_rest_shear_budget_nonneg⟩
  have q1 : q<1 := by exact_mod_cast Qp
  have p1 : p<1 := by exact_mod_cast Pp
  have Sym (y:SpaceModel) (Y:R₀<‖y‖) : (G y).transpose=G y := by
    let z:=normOriginalRestDensityTimeZero y
    have E : normOriginalRestDensitySpatialCL z=y := norm_actual_original_density_timeZero_reads_same_X y
    have Z : R₀<‖normOriginalRestDensitySpatialCL z‖ := E.symm ▸ Y
    have Eq := same z Z
    rw [E] at Eq
    rw [←Eq]
    exact P₀.sym z
  obtain ⟨R,_,RR,u,U⟩ := norm_actual_original_preharmonic_rest_produces_same_four_smooth_scalar_waves
    P₀.g G R₀ β δ α η δ0 δ1 βδ α0 α1 η0 S W Sym same
  let O:=normActualRestPhysicalFarCoordinates R
  let P:=P₀.restrict (norm_actual_rest_physical_far_open R)
    (fun x (X:x∈O)=>RR.trans (show R<‖normOriginalRestDensitySpatialCL x‖ from X))
  have grad (i:Ix4) (j:Ix3) (x:SpaceModel) :
      |graphDir (endUnitAxis j) (u i) x|≤η*normHarmonicRadius x^(-δ) := ((U i).2.2.2.2.1 j).1 x
  have L : LipschitzWith q (normActualRestWholeHarmonicDisplacement u) :=
    norm_actual_rest_whole_harmonic_displacement_small_lipschitz u δ η δ0.le η0.le (fun i=>(U i).1) grad
  have M : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u) :=
    norm_actual_original_rest_correction_vector_small_lipschitz u δ η δ0.le η0.le (fun i=>(U i).1) (fun i=>grad i.succ)
  let I:=normActualRestSpatialInverse (normActualRestWholeHarmonicDisplacement u) q q1 L
  let V:=I ⁻¹' O
  obtain ⟨A,AC,AI,far⟩ := norm_actual_original_same_four_smooth_waves_produce_oriented_physical_shear
    u R (fun i=>(U i).2.1) (fun i=>(U i).2.2.1) P
    (fun z Z i=>(U i).2.2.2.1 z Z) q q1 L p p1 M
  have prices (i:Ix4) : ContDiff ℝ 2 (u i) ∧ u i 0=0 ∧
      (∀j:Ix3,NormHarmonicSourcePrice δ α η (graphDir (endUnitAxis j) (u i))) ∧
      ∀j l:Ix3,NormHarmonicSourcePrice (1+δ) α η
        (graphDir (endUnitAxis j) (graphDir (endUnitAxis l) (u i))) :=
    ⟨(U i).1,(U i).2.1,(U i).2.2.2.2.1,(U i).2.2.2.2.2⟩
  have Inv := norm_actual_rest_spatial_inverse_two_exact_identities
    (normActualRestWholeHarmonicDisplacement u) q q1 L
  have R₁ (z:SpaceTimeModel) : normActualRestWholeHarmonicCoordinates u (I z)=z := Inv.1 z
  have R₂ (z:SpaceTimeModel) : I (normActualRestWholeHarmonicCoordinates u z)=z := Inv.2 z
  have Rs (z:SpaceTimeModel) : normOriginalRestDensitySpatialCL (I z)+
      normOriginalRestHarmonicSpatialDisplacement u (normOriginalRestDensitySpatialCL (I z))=
        normOriginalRestDensitySpatialCL z := by
    rw [←norm_actual_rest_whole_harmonic_same_spatial_shear u (I z),R₁ z]
  refine ⟨R,RR,(1+(p:ℝ))*R,V,u,η,η0,Qp,prices,far,I,R₁,R₂,
    norm_actual_rest_whole_inverse_translates_same_time u q q1 L,Rs,P,rfl,rfl,rfl,rfl,rfl,A,AC,AI,?_⟩
  obtain ⟨Ag,AF,Ae,Am,Ao⟩ := A.physical_chart_is_literal
  exact ⟨Ag.trans (by rw [AI]; rfl),AF.trans (by rw [AI]; rfl),Ae.trans (by rw [AI]; rfl),
    Am.trans (by rw [AI]; rfl),Ao⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_original_smooth_preharmonic_rest_produces_same_harmonic_chart_with_global_inverse

