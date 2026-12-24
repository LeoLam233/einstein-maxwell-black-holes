import integration_tod3.RestActualLapseMassEnergyPointwise
import TOD4_GRAPH_ACTUAL_MASS_NORMAL_FLUX_R3

/-! Products in the actual original graph conormal. The treatment
uses only C30R's original w_o=O_2(r⁻¹); it does not assume
stronger decay of the height or replace the intrinsic metric. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford ContinuousLinearMap
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restMassConormalCorrection (f : SpaceModel→ℝ) (γ : SpatialCov2)
    (w : SpaceModel→Ix3→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3, f x^2*((γ x)⁻¹ i j)*w x i*w x j

theorem rest_actual_original_graph_conormal_direction
    (N f q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (nD : DifferentiableAt ℝ N x) (fD : DifferentiableAt ℝ f x) (qD : DifferentiableAt ℝ q x)
    (D0 : 1-q x≠0)
    (same : (fun y=> N y^2)=ᶠ[𝓝 x](fun y=>f y/(1-q y))) :
    N x*normCutSpatialPartial N x i=
      (normCutSpatialPartial f x i*(1-q x)+f x*normCutSpatialPartial q x i)/(2*(1-q x)^2) := by
  let d := endUnitAxis i
  let L := fun t : ℝ=>x+t•d
  have LD : HasDerivAt L d 0 := by
    have H := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const d)
    have e : (fun _ : ℝ=>x)+(fun t=>id t • d)=L := rfl
    rw [e,one_smul,zero_add] at H
    exact H
  have L0 : L 0=x := by simp [L]
  have hs (u : SpaceModel→ℝ) (uD : DifferentiableAt ℝ u x) :
      HasDerivAt (u ∘ L) (normCutSpatialPartial u x i) 0 := by
    unfold normCutSpatialPartial
    have dv : HasFDerivAt u (fderiv ℝ u x) (L 0) := L0.symm ▸ uD.hasFDerivAt
    exact dv.comp_hasDerivAt 0 LD
  have eq : (fun t : ℝ=>(N ∘ L) t^2)=ᶠ[𝓝 0] actualLapseConormalSquare (f ∘ L) (q ∘ L) := by
    have H := LD.continuousAt.tendsto
    rw [L0] at H
    exact H.eventually same
  simpa only [Function.comp_apply,L0] using actualLapse_normal_flux_exact_of_conormal (N ∘ L) (f ∘ L) (q ∘ L)
    0 _ _ _ (hs N nD) (hs f fD) (hs q qD) (by rw [Function.comp_apply,L0]; exact D0) eq

theorem rest_actual_conormal_correction_derivative
    (f : SpaceModel→ℝ) (γ : SpatialCov2) (w : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (a : Ix3) (fD : DifferentiableAt ℝ f x)
    (gD : ∀ i j,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x)
    (wD : ∀ i,DifferentiableAt ℝ (fun y=>w y i) x) :
    normCutSpatialPartial (restMassConormalCorrection f γ w) x a=
      ∑ i : Ix3,∑ j : Ix3,
        (2*f x*normCutSpatialPartial f x a*(γ x)⁻¹ i j*w x i*w x j+
        f x^2*normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x a*w x i*w x j+
        f x^2*(γ x)⁻¹ i j*normCutSpatialPartial (fun y=>w y i) x a*w x j+
        f x^2*(γ x)⁻¹ i j*w x i*normCutSpatialPartial (fun y=>w y j) x a) := by
  unfold restMassConormalCorrection
  have D (i j : Ix3) := (((fD.hasFDerivAt.pow 2).mul (gD i j).hasFDerivAt).mul
      (wD i).hasFDerivAt).mul (wD j).hasFDerivAt
  have E := (HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _=>
    HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _=>D i j))).fderiv
  simp only [Pi.mul_apply] at E
  unfold normCutSpatialPartial
  rw [E,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [add_apply,smul_apply,smul_eq_mul,
    Nat.reduceSub,pow_one,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem rest_actual_graph_conormal_prices_from_true_first_jets
    (f : SpaceModel→ℝ) (γ : SpatialCov2) (w : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (a : Ix3) (ρ A B D : ℝ) (r1 : 1≤ρ)
    (A0 : 0≤A) (B0 : 0≤B) (D0 : 0≤D)
    (fD : DifferentiableAt ℝ f x) (gD : ∀ i j,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x)
    (wD : ∀ i,DifferentiableAt ℝ (fun y=>w y i) x)
    (F : |f x|≤A) (DF : |normCutSpatialPartial f x a|≤A/ρ^2)
    (G : ∀ i j,|(γ x)⁻¹ i j|≤B)
    (DG : ∀ i j,|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x a|≤B/ρ^2)
    (W : ∀ i,|w x i|≤D/ρ)
    (DW : ∀ i,|normCutSpatialPartial (fun y=>w y i) x a|≤D/ρ^2) :
    |restMassConormalCorrection f γ w x|≤9*A^2*B*D^2/ρ^2 ∧
    |normCutSpatialPartial (restMassConormalCorrection f γ w) x a|≤45*A^2*B*D^2/ρ^3 := by
  have r0 : 0<ρ := zero_lt_one.trans_le r1
  have nF : |f x|^2≤A^2 := pow_le_pow_left₀ (abs_nonneg _) F 2
  have B₀ (i j : Ix3) : |f x^2*((γ x)⁻¹ i j)*w x i*w x j|≤A^2*B*D^2/ρ^2 := by
    simp only [abs_mul,abs_pow]
    exact (mul_le_mul (mul_le_mul (mul_le_mul nF (G i j) (abs_nonneg _) (sq_nonneg _))
      (W i) (abs_nonneg _) (by positivity)) (W j) (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [r0.ne'])
  have Sum (X : Ix3→Ix3→ℝ) (J : ℝ) (H : ∀ i j,|X i j|≤J) :
      |∑ i : Ix3,∑ j : Ix3,X i j|≤9*J := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e : (∑ i : Ix3,|∑ j : Ix3,X i j|)≤∑ i : Ix3,∑ j : Ix3,J :=
      Finset.sum_le_sum (fun i _=>(Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j _=>H i j)))
    exact e.trans_eq (by simp [Finset.sum_const,nsmul_eq_mul]; ring)
  constructor
  · unfold restMassConormalCorrection
    exact (Sum _ _ B₀).trans_eq (by ring)
  · rw [rest_actual_conormal_correction_derivative f γ w x a fD gD wD]
    have H (i j : Ix3) :
        |2*f x*normCutSpatialPartial f x a*(γ x)⁻¹ i j*w x i*w x j+
        f x^2*normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x a*w x i*w x j+
        f x^2*(γ x)⁻¹ i j*normCutSpatialPartial (fun y=>w y i) x a*w x j+
        f x^2*(γ x)⁻¹ i j*w x i*normCutSpatialPartial (fun y=>w y j) x a|
          ≤5*(A^2*B*D^2/ρ^3) := by
      let P := A^2*B*D^2/ρ^3
      have C : A^2*B*D^2/ρ^4≤P := by
        unfold P
        have e : ρ^3≤ρ^4 := calc
          ρ^3 = ρ^3*1 := by rw [mul_one]
          _ ≤ ρ^3*ρ := mul_le_mul_of_nonneg_left r1 (by positivity)
          _ = ρ^4 := (pow_succ ρ 3).symm
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) e
      have b1 : |2*f x*normCutSpatialPartial f x a*(γ x)⁻¹ i j*w x i*w x j|≤2*P := by
        simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        have m1 := mul_le_mul_of_nonneg_left F (by norm_num : (0:ℝ)≤2)
        have m2 := mul_le_mul m1 DF (abs_nonneg _) (by positivity)
        have m3 := mul_le_mul m2 (G i j) (abs_nonneg _) (by positivity)
        have m4 := mul_le_mul m3 (W i) (abs_nonneg _) (by positivity)
        have m5 := mul_le_mul m4 (W j) (abs_nonneg _) (by positivity)
        exact (m5.trans_eq (by field_simp [r0.ne'] : _=2*(A^2*B*D^2/ρ^4))).trans
          (mul_le_mul_of_nonneg_left C (by norm_num))
      have b2 : |f x^2*normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x a*w x i*w x j|≤P := by
        simp only [abs_mul,abs_pow]
        exact ((mul_le_mul (mul_le_mul (mul_le_mul nF (DG i j) (abs_nonneg _) (sq_nonneg _))
          (W i) (abs_nonneg _) (by positivity)) (W j) (abs_nonneg _) (by positivity)).trans_eq
          (by field_simp [r0.ne'] : _=A^2*B*D^2/ρ^4)).trans C
      have b3 : |f x^2*(γ x)⁻¹ i j*normCutSpatialPartial (fun y=>w y i) x a*w x j|≤P := by
        simp only [abs_mul,abs_pow]
        exact (mul_le_mul (mul_le_mul (mul_le_mul nF (G i j) (abs_nonneg _) (sq_nonneg _))
          (DW i) (abs_nonneg _) (by positivity)) (W j) (abs_nonneg _) (by positivity)).trans_eq
          (by unfold P; field_simp [r0.ne'])
      have b4 : |f x^2*(γ x)⁻¹ i j*w x i*normCutSpatialPartial (fun y=>w y j) x a|≤P := by
        simp only [abs_mul,abs_pow]
        exact (mul_le_mul (mul_le_mul (mul_le_mul nF (G i j) (abs_nonneg _) (sq_nonneg _))
          (W i) (abs_nonneg _) (by positivity)) (DW j) (abs_nonneg _) (by positivity)).trans_eq
          (by unfold P; field_simp [r0.ne'])
      exact ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
        ((abs_add_le ..).trans (add_le_add b1 b2)) b3)) b4)).trans_eq (by unfold P; ring)
    exact (Sum _ _ H).trans_eq (by ring)

#print axioms rest_actual_original_graph_conormal_direction
#print axioms rest_actual_conormal_correction_derivative
#print axioms rest_actual_graph_conormal_prices_from_true_first_jets
end
end EMClassification.Tod3.RestHarmonic
