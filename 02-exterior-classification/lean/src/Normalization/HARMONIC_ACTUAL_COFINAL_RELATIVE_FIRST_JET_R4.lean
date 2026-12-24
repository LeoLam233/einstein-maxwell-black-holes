import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_FIRST_JET_ALGEBRA_R5
import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_END_DET_R3

/-! Carry the original relative O₂ data at the lower, actual O₁ rate
under the very same cofinal end map. -/
namespace EMClassification
open Set Filter Function Tod4
open EMClassification.Tod3.RestNewton
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_two_cartesian_jets_imply_true_relative_first_jet
    (f:SpaceModel→ℝ) (a R β b C:ℝ) (C0:0≤C) (b0:0≤b) (B:b≤β)
    (F:NormActualRelativeEndTwoJet f a {x:SpaceModel|R<‖x‖} β C) :
    NormActualRestRelativeFirstJet f a b := by
  refine ⟨max R 1,C,le_max_right _ _,C0,?_⟩
  intro x X
  have L := F x ((le_max_left _ _).trans_lt X)
  have r1 : 1≤‖x‖ := ((le_max_right R 1).trans_lt X).le
  have r0 : 0<‖x‖ := zero_lt_one.trans_le r1
  have rρ : ‖x‖≤normHarmonicRadius x := by unfold normHarmonicRadius;linarith
  have move (c d:ℝ) (c0:c≤0) (P:c≤d) : normHarmonicRadius x^c≤‖x‖^d :=
    (Real.rpow_le_rpow_of_nonpos r0 rρ c0).trans (Real.rpow_le_rpow_of_exponent_le r1 P)
  refine ⟨L.reg.differentiableAt (by decide),L.value.trans
    (mul_le_mul_of_nonneg_left (move (-β) (-b) (by linarith) (by linarith)) C0),?_⟩
  intro i
  exact (L.first i).trans
    (mul_le_mul_of_nonneg_left (move (-1-β) (-b-1) (by linarith) (by linarith)) C0)

theorem norm_actual_same_cofinal_map_transports_relative_first_jet
    (f:SpaceModel→ℝ) (J:SpaceModel→SpaceModel) (a b R K D:ℝ)
    (b0:0≤b) (K0:0<K) (D0:0≤D) (R0:0≤R)
    (F:NormActualRestRelativeFirstJet f a b)
    (Size:∀x:SpaceModel,R<‖x‖→‖x‖≤K*‖J x‖)
    (Jd:∀x:SpaceModel,R<‖x‖→DifferentiableAt ℝ J x ∧ ‖fderiv ℝ J x‖≤D) :
    NormActualRestRelativeFirstJet (f ∘ J) a b := by
  obtain ⟨S,C,S1,C0,F⟩ := F
  let p := ∑ i:Ix3,‖normActualEuclideanAxisProjection i‖
  have p0 : 0≤p := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  let M:=max C (C*p)
  have M0 : 0≤M := C0.trans (le_max_left _ _)
  have Df (y:SpaceModel) (Y:S<‖y‖) : |f y-a|≤M*‖y‖^(-b) ∧
      DifferentiableAt ℝ (fun z=>f z-a) y ∧ ‖fderiv ℝ (fun z=>f z-a) y‖≤M*‖y‖^(-b-1) := by
    obtain ⟨G,U,P⟩ := F y Y
    refine ⟨U.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)),
      (G.hasFDerivAt.sub_const a).differentiableAt,?_⟩
    rw [(G.hasFDerivAt.sub_const a).fderiv]
    have E := norm_actual_spatial_linear_norm_from_axes (fderiv ℝ f y) (C*‖y‖^(-b-1))
      (mul_nonneg C0 (Real.rpow_nonneg (norm_nonneg _) _)) (fun i=>by
        rw [Real.norm_eq_abs];exact P i)
    exact E.trans (by
      calc
        _=(C*p)*‖y‖^(-b-1) := by change C*‖y‖^(-b-1)*p=_;ring
        _≤_ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have A := norm_actual_original_scalar_first_jet_rate_under_same_end_rechart
    (fun z=>f z-a) J b R S K M D b0 K0 M0 D0 R0 (zero_le_one.trans S1) Size Jd Df
  obtain ⟨T,L,L0,V,P⟩ := A
  let S₀:=max (max R (K*S)) (max T 1)
  refine ⟨S₀,L,(le_max_right T 1).trans (le_max_right _ _),L0,?_⟩
  intro x X
  have r : R<‖x‖ := ((le_max_left R (K*S)).trans (le_max_left _ _)).trans_lt X
  have v : T<‖x‖ := ((le_max_left T 1).trans (le_max_right _ _)).trans_lt X
  have y : S<‖J x‖ := by
    have E := ((le_max_right R (K*S)).trans (le_max_left _ _)).trans_lt X
    by_contra h
    exact (not_lt_of_ge ((Size x r).trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) K0.le))) E
  have d := (F _ y).1.comp x (Jd x r).1
  refine ⟨d,V x v,?_⟩
  intro i
  have ED := P x v i
  change |fderiv ℝ (fun z=>(f ∘ J) z-a) x (endUnitAxis i)|≤L*‖x‖^(-b-1) at ED
  rw [(d.hasFDerivAt.sub_const a).fderiv] at ED
  exact ED

end
end EMClassification
#print axioms EMClassification.norm_actual_two_cartesian_jets_imply_true_relative_first_jet
#print axioms EMClassification.norm_actual_same_cofinal_map_transports_relative_first_jet

