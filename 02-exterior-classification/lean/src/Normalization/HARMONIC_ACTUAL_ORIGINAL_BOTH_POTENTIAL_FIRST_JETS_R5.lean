import TOD2_NORM_HARMONIC_ACTUAL_COFINAL_RELATIVE_FIRST_JET_R4
import TOD2_NORM_HARMONIC_ACTUAL_SAME_PHYSICAL_REST_PRIMITIVE_READ_R9
import TOD4_ACTUAL_AF_ORIGINAL_CONTRACTION_BOUND_R3
import TOD4_ACTUAL_AF_MAXWELL_FROM_ORIGINAL_INPUT

/-! True unfilled Maxwell potential first jets on the same old
constant-rest chart, from the two original Maxwell contractions. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped ContDiff Topology BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem norm_actual_rest_relative_first_jet_at_smaller_exponent
    (f:SpaceModel→ℝ) (a b d:ℝ) (h:d≤b)
    (F:NormActualRestRelativeFirstJet f a b) :
    NormActualRestRelativeFirstJet f a d := by
  obtain ⟨R,C,R1,C0,F⟩ := F
  refine ⟨R,C,R1,C0,?_⟩
  intro x X
  have r1 := R1.trans X.le
  obtain ⟨D,V,G⟩ := F x X
  refine ⟨D,V.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 (by linarith)) C0),?_⟩
  intro i
  exact (G i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 (by linarith)) C0)

theorem ClassificationInput.norm_actual_original_selected_scalar_has_native_first_jet
    (H:ClassificationInput (M:=M) (S:=S)) (f:M→ℝ) (B:MetricField M)
    (P:∀y∈H.outside,HasMFDerivAt STModel RModel f y (B y (H.T y)))
    (R C T D b:ℝ) (D0:0≤D)
    (V:∀x:SpaceModel,R<‖x‖→‖f (H.selectedEnd.ι x)‖≤C*‖x‖^(-b))
    (F:∀x:SpaceModel,T<‖x‖→‖originalTailMaxwellContraction H B x‖≤D*‖x‖^(-b-1)) :
    NormActualRestRelativeFirstJet (f ∘ H.selectedEnd.ι) 0 b := by
  let R₀:=max (max H.R 1) (max R T)
  let s:=∑ i:Ix3,‖endUnitAxis i‖
  let K:=max C (D*s)
  have s0 : 0≤s := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have K0 : 0≤K := (mul_nonneg D0 s0).trans (le_max_right _ _)
  refine ⟨R₀,K,(le_max_right H.R 1).trans (le_max_left _ _),K0,?_⟩
  intro x X
  have hHx := ((le_max_left H.R 1).trans (le_max_left _ _)).trans_lt X
  have hRx := ((le_max_left R T).trans (le_max_right _ _)).trans_lt X
  have hTx := ((le_max_right R T).trans (le_max_right _ _)).trans_lt X
  have d := actualOriginalTailPrimitive_hasFDerivAt H B f P x hHx
  refine ⟨d.differentiableAt,?_,?_⟩
  · rw [Function.comp_apply,sub_zero,←Real.norm_eq_abs]
    exact (V x hRx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  · intro i
    change |fderiv ℝ (f ∘ H.selectedEnd.ι) x (endUnitAxis i)|≤_
    rw [d.fderiv,←Real.norm_eq_abs]
    have hL : ‖endUnitAxis i‖≤s :=
      Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset Ix3))=>norm_nonneg (endUnitAxis j)) (Finset.mem_univ i)
    calc
      _≤‖originalTailMaxwellContraction H B x‖*‖endUnitAxis i‖ :=
        (originalTailMaxwellContraction H B x).le_opNorm _
      _≤(D*‖x‖^(-b-1))*s := mul_le_mul (F x hTx) hL (norm_nonneg _) (by positivity)
      _=(D*s)*‖x‖^(-b-1) := by ring
      _≤_ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem ClassificationInput.norm_actual_original_two_Maxwell_selected_scalar_native_jets
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (p q:M→ℝ)
    (P:∀y∈H.outside,HasMFDerivAt STModel RModel p y (H.F y (H.T y)))
    (Q:∀y∈H.outside,HasMFDerivAt STModel RModel q y (actualOrientedDual o H.g H.F y (H.T y)))
    (C:∃ Rₚ>0,∃ Cₚ>0,∀x:SpaceModel,max (2*Rₚ) (Rₚ+1)<‖x‖→
      ‖p (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
      ‖q (H.selectedEnd.ι x)‖≤originalPotentialPrice Cₚ (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ)) :
    NormActualRestRelativeFirstJet (p ∘ H.selectedEnd.ι) 0 (H.selectedEnd.exponent/2) ∧
    NormActualRestRelativeFirstJet (q ∘ H.selectedEnd.ι) 0 (H.selectedEnd.exponent/2) := by
  obtain ⟨R₀,_,C₀,C₀0,hT⟩ := H.norm_original_Killing_component_uniform_bound
  obtain ⟨R,_,D,D0,S⟩ := actualOriginalBothTailContractions_decay H o R₀ C₀ C₀0 hT
  obtain ⟨Rₚ,_,Cₚ,_,V⟩ := C
  let b:=H.selectedEnd.exponent/2
  have vE : -H.selectedEnd.exponent/2 = -b := by unfold b;ring
  have dE : -1-H.selectedEnd.exponent/2 = -b-1 := by unfold b;ring
  refine ⟨H.norm_actual_original_selected_scalar_has_native_first_jet p H.F P _ _ R D b D0.le
    (fun x X=>by rw [←vE];exact (V x X).1) (fun x X=>by rw [←dE];exact (S x X).1),
    H.norm_actual_original_selected_scalar_has_native_first_jet q _ Q _ _ R D b D0.le
    (fun x X=>by rw [←vE];exact (V x X).2) (fun x X=>by rw [←dE];exact (S x X).2)⟩

theorem norm_actual_same_linear_rest_recharts_original_scalar_first_jet
    (m:SpaceModel) (a b:ℝ) (b0:0≤b) (w:SpaceModel→ℝ) (F:NormActualRestRelativeFirstJet w 0 b) :
    NormActualRestRelativeFirstJet (fun y=>a⁻¹*w ((normOriginalRestSpatialFrame m).symm y)) 0 b := by
  let J := (normOriginalRestSpatialFrame m).symm
  let K := 1+‖J.symm.toContinuousLinearMap‖
  have K0 : 0<K := by unfold K;positivity
  have Size (x:SpaceModel) (_:0<‖x‖) : ‖x‖≤K*‖J x‖ := by
    have E : ‖x‖≤‖J.symm.toContinuousLinearMap‖*‖J x‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe,J.symm_apply_apply] using J.symm.toContinuousLinearMap.le_opNorm (J x)
    exact E.trans (mul_le_mul_of_nonneg_right (by unfold K;linarith) (norm_nonneg _))
  have Jd (x:SpaceModel) (_:0<‖x‖) : DifferentiableAt ℝ (fun y=>J y) x ∧
      ‖fderiv ℝ (fun y=>J y) x‖≤‖J.toContinuousLinearMap‖ :=
    ⟨J.toContinuousLinearMap.differentiableAt,by
      have d : HasFDerivAt (fun y=>J y) J.toContinuousLinearMap x := J.toContinuousLinearMap.hasFDerivAt
      rw [d.fderiv]⟩
  have F' := norm_actual_same_cofinal_map_transports_relative_first_jet w J 0 b 0 K
    ‖J.toContinuousLinearMap‖ b0 K0 (norm_nonneg _) le_rfl F Size Jd
  simpa only [Function.comp_apply,mul_zero] using norm_actual_rest_relative_first_jet_mul
    (fun _:SpaceModel=>a⁻¹) (w ∘ J) a⁻¹ 0 b b0 (norm_actual_rest_relative_first_jet_const a⁻¹ b) F'

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_relative_first_jet_at_smaller_exponent
#print axioms EMClassification.ClassificationInput.norm_actual_original_selected_scalar_has_native_first_jet
#print axioms EMClassification.ClassificationInput.norm_actual_original_two_Maxwell_selected_scalar_native_jets
#print axioms EMClassification.norm_actual_same_linear_rest_recharts_original_scalar_first_jet

