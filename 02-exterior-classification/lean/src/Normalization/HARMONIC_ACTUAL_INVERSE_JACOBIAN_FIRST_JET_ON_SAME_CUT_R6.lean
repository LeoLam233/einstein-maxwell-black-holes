import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_FIRST_JET_ALGEBRA_R5
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The first jet of the actual change-of-chart matrix is read from the
same spacetime inverse's first and second differentials, on the same cut. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "CL" => (SpaceTimeModel→L[ℝ]SpaceTimeModel)

set_option maxHeartbeats 650000 in
theorem norm_actual_first_jet_of_inverse_jacobian_on_same_cut
    (J:X→X) (h:SpaceModel→X) (L:SpaceModel→L[ℝ]X) (b R C D:ℝ)
    (R1:1≤R) (b0:0≤b) (C0:0≤C) (D0:0≤D)
    (H:∀x:SpaceModel,R<‖x‖→HasFDerivAt h L x)
    (Q:∀x:SpaceModel,R<‖x‖→DifferentiableAt ℝ (fderiv ℝ J) (h x) ∧
      ‖fderiv ℝ J (h x)-ContinuousLinearMap.id ℝ X‖≤C*normHarmonicRadius x^(-b) ∧
      ‖fderiv ℝ (fderiv ℝ J) (h x)‖≤D*normHarmonicRadius x^(-b-1)) (i j:Ix4) :
    NormActualRestRelativeFirstJet
      (fun x=>axisRead i (fderiv ℝ J (h x) (eAxis j))) (axisRead i (eAxis j)) b := by
  let O:=axisRead i
  let v:=eAxis j
  let Z:=∑ i:Ix3,‖endUnitAxis i‖
  let E:=‖O‖*‖v‖*C
  let F:=‖O‖*‖v‖*D*‖L‖*Z
  have Z0 : 0≤Z := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have E0 : 0≤E := by unfold E;positivity
  refine ⟨R,max E F,R1,E0.trans (le_max_left _ _),?_⟩
  intro x Hx
  obtain ⟨K,KC,KD⟩ := Q x Hx
  let A:=fderiv ℝ J (h x)
  let B:=fderiv ℝ (fderiv ℝ J) (h x)
  have dx := K.hasFDerivAt.comp x (H x Hx)
  have fx := O.hasFDerivAt.comp x (dx.clm_apply (hasFDerivAt_const (c:=v) x))
  have f0 : DifferentiableAt ℝ (fun x=>O (fderiv ℝ J (h x) v)) x := fx.differentiableAt
  have r0 : 0<‖x‖ := zero_lt_one.trans (R1.trans_lt Hx)
  have rρ : ‖x‖≤normHarmonicRadius x := by unfold normHarmonicRadius;linarith
  have move (σ:ℝ) (σ0:σ≤0) : normHarmonicRadius x^σ≤‖x‖^σ :=
    Real.rpow_le_rpow_of_nonpos r0 rρ σ0
  refine ⟨f0,?_,?_⟩
  · change |O (A v)-O v|≤_
    rw [←O.map_sub,←Real.norm_eq_abs]
    let B₀:=A-ContinuousLinearMap.id ℝ X
    change ‖O (B₀ v)‖≤_
    have BC := (B₀.le_opNorm v).trans (mul_le_mul_of_nonneg_right KC (norm_nonneg _))
    calc
      _≤‖O‖*‖B₀ v‖ := O.le_opNorm _
      _≤‖O‖*(C*normHarmonicRadius x^(-b)*‖v‖) := mul_le_mul_of_nonneg_left BC (norm_nonneg _)
      _=E*normHarmonicRadius x^(-b) := by unfold E;ring
      _≤E*‖x‖^(-b) := mul_le_mul_of_nonneg_left (move _ (neg_nonpos.mpr b0)) E0
      _≤_ := mul_le_mul_of_nonneg_right (le_max_left E F) (Real.rpow_nonneg r0.le _)
  · intro k
    let u:=endUnitAxis k
    have Uk : ‖u‖≤Z := Finset.single_le_sum
      (fun i (_:i∈(Finset.univ:Finset Ix3))=>norm_nonneg (endUnitAxis i)) (Finset.mem_univ k)
    have POS : -b-1≤0 := by linarith
    have Du : ‖L u‖≤‖L‖*Z := (L.le_opNorm u).trans (mul_le_mul_of_nonneg_left Uk (norm_nonneg _))
    have T0 : 0≤D*normHarmonicRadius x^(-b-1) := mul_nonneg D0
      (Real.rpow_nonneg (r0.le.trans rρ) _)
    have DB := (B.le_opNorm (L u)).trans (mul_le_mul KD Du (norm_nonneg _) T0)
    have DBv := ((B (L u)).le_opNorm v).trans (mul_le_mul_of_nonneg_right DB (norm_nonneg _))
    have eq : graphDir (endUnitAxis k) (fun x=>O (fderiv ℝ J (h x) v)) x=O (B (L u) v) := by
      change fderiv ℝ (fun x=>O (fderiv ℝ J (h x) v)) x u=_
      have Y : fderiv ℝ (fun y=>O (fderiv ℝ J (h y) v)) x =
          O.comp ((fderiv ℝ J (h x)).comp 0 + (B.comp L).flip v) := fx.fderiv
      rw [Y]
      simp
    have F0 : 0≤F := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (norm_nonneg _) (norm_nonneg _)) D0) (norm_nonneg _)) Z0
    rw [eq,←Real.norm_eq_abs]
    calc
      _≤‖O‖*‖B (L u) v‖ := O.le_opNorm _
      _≤‖O‖*(D*normHarmonicRadius x^(-b-1)*(‖L‖*Z)*‖v‖) :=
        mul_le_mul_of_nonneg_left DBv (norm_nonneg _)
      _=F*normHarmonicRadius x^(-b-1) := by unfold F;ring
      _≤F*‖x‖^(-b-1) := mul_le_mul_of_nonneg_left (move _ POS) F0
      _≤_ := mul_le_mul_of_nonneg_right (le_max_right E F) (Real.rpow_nonneg r0.le _)

end
end EMClassification
#print axioms EMClassification.norm_actual_first_jet_of_inverse_jacobian_on_same_cut

