import integration_tod3.RestActualExteriorJetCutBridge
import TOD2_NORM_HARMONIC_ACTUAL_INVERSE_SAME_RADIAL_WEIGHTS_R2

/-! Carry both actual Maxwell potentials from the original cut into
the actual harmonic cut without resetting their normalization. A
single fixed coordinate derivative bound suffices for their first jet. -/
namespace EMClassification
open Set Filter Function Tod4
open EMClassification.Tod3.RestNewton
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_negative_power_of_same_cofinal_radius
    (r R K b:ℝ) (r0:0<r) (K0:0<K) (b0:0≤b) (H:r≤K*R) :
    R^(-b)≤K^b*r^(-b) := by
  have W : r/K≤R := (div_le_iff₀ K0).mpr (by simpa only [mul_comm] using H)
  have E := Real.rpow_le_rpow_of_nonpos (div_pos r0 K0) W (neg_nonpos.mpr b0)
  convert E using 1
  rw [Real.div_rpow r0.le K0.le,Real.rpow_neg K0.le,div_inv_eq_mul,mul_comm]

theorem norm_actual_original_scalar_first_jet_rate_under_same_end_rechart
    (w:SpaceModel→ℝ) (J:SpaceModel→SpaceModel) (σ R S K C D:ℝ)
    (σ0:0≤σ) (K0:0<K) (C0:0≤C) (D0:0≤D)
    (R0:0≤R) (_S0:0≤S)
    (Size:∀x:SpaceModel,R<‖x‖→‖x‖≤K*‖J x‖)
    (Jd:∀x:SpaceModel,R<‖x‖→DifferentiableAt ℝ J x ∧ ‖fderiv ℝ J x‖≤D)
    (wD:∀y:SpaceModel,S<‖y‖→
      |w y|≤C*‖y‖^(-σ) ∧ DifferentiableAt ℝ w y ∧ ‖fderiv ℝ w y‖≤C*‖y‖^(-σ-1)) :
    RestActualExteriorFirstJetRate (w ∘ J) σ := by
  let A:=max R (K*S)
  let L:=∑i:Ix3,‖endUnitAxis i‖
  let d₀:=C*K^σ
  let d₁:=C*D*L*K^(σ+1)
  have Ln : 0≤L := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have V (x:SpaceModel) (X:A<‖x‖) : R<‖x‖ ∧ S<‖J x‖ := by
    have RX := (le_max_left R (K*S)).trans_lt X
    have G := Size x RX
    have SK := (le_max_right R (K*S)).trans_lt X
    refine ⟨RX,?_⟩
    by_contra h
    exact (not_lt_of_ge (G.trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) K0.le))) SK
  have d0 : 0≤d₀ := by unfold d₀;positivity
  refine ⟨A,max d₀ d₁,d0.trans (le_max_left _ _),?_ ,?_⟩
  · intro x X
    obtain ⟨RX,SX⟩ := V x X
    have hd := Size x RX
    have P := norm_actual_negative_power_of_same_cofinal_radius ‖x‖ ‖J x‖ K σ (R0.trans_lt RX) K0 σ0 hd
    calc
      |(w ∘ J) x|≤C*‖J x‖^(-σ) := (wD _ SX).1
      _≤C*(K^σ*‖x‖^(-σ)) := mul_le_mul_of_nonneg_left P C0
      _=d₀*‖x‖^(-σ) := by unfold d₀;ring
      _≤_ := mul_le_mul_of_nonneg_right (le_max_left d₀ d₁) (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x X i
    obtain ⟨RX,SX⟩ := V x X
    obtain ⟨Jc,JP⟩ := Jd x RX
    obtain ⟨_,wd,wP⟩ := wD _ SX
    have P := norm_actual_negative_power_of_same_cofinal_radius ‖x‖ ‖J x‖ K (σ+1)
      (R0.trans_lt RX) K0 (by linarith) (Size x RX)
    rw [show -(σ+1)= -σ-1 by ring] at P
    have hL : ‖endUnitAxis i‖≤L :=
      Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset Ix3))=>norm_nonneg (endUnitAxis j))
        (Finset.mem_univ _)
    have Df := wd.hasFDerivAt.comp x Jc.hasFDerivAt
    change |fderiv ℝ (w ∘ J) x (endUnitAxis i)|≤_
    rw [Df.fderiv,ContinuousLinearMap.comp_apply,←Real.norm_eq_abs]
    calc
      _≤‖fderiv ℝ w (J x)‖*‖fderiv ℝ J x (endUnitAxis i)‖ := (fderiv ℝ w (J x)).le_opNorm _
      _≤(C*‖J x‖^(-σ-1))*(D*L) := by
        apply mul_le_mul wP _ (norm_nonneg _) (by positivity)
        exact ((fderiv ℝ J x).le_opNorm _).trans (mul_le_mul JP hL (norm_nonneg _) D0)
      _≤(C*(K^(σ+1)*‖x‖^(-σ-1)))*(D*L) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P C0) (mul_nonneg D0 Ln)
      _=d₁*‖x‖^(-σ-1) := by unfold d₁;ring
      _≤_ := mul_le_mul_of_nonneg_right (le_max_right d₀ d₁) (Real.rpow_nonneg (norm_nonneg _) _)

end
end EMClassification
#print axioms EMClassification.norm_actual_negative_power_of_same_cofinal_radius
#print axioms EMClassification.norm_actual_original_scalar_first_jet_rate_under_same_end_rechart
