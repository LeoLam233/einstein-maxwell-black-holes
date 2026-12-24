import C30RTod5TheSameDegenerateRoundedStationaryModelHasExactlyTheOriginalRadialCurrentDerivativeAsItsCurvatureR7
import C30RTod5TheActualSignedEndBarrierKeepsItsExactPhysicalPowerGraphOutsideTheRoundedJoinR3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ang" => ℝ × ℝ

/-- On the original signed rounded cap, the smooth extension of the
real power height is a genuine strict upper barrier for the same
physical metric, including the seam. Its negative is a true lower
barrier, with the very same pressure. The radial derivative is the
signed differential, not the derivative of the regularized radius. -/
theorem c30rTod5_the_original_rounded_degenerate_power_height_and_its_negative_are_spacelike_and_have_opposite_strict_physical_curvatures_through_the_join
    (R u v ref cap : ℝ) (u₀ : 0<u) (uv : u<v) (vR : v<R)
    (refO : ref∈Ioo v R) (capO : cap∈Ioo v R)
    (x Q β : ℝ → ℝ)
    (xC : ContDiffOn ℝ ∞ x (Ioo (-R) R)) (QC : ContDiffOn ℝ ∞ Q (Ioo (-R) R))
    (xp : ∀ s∈Ioo (-R) R, 0<x s) (xe : ∀ s∈Ioo (-R) R, x (-s)=x s)
    (qneg : ∀ s∈Ico (0:ℝ) R,Q s<0) (qdec : ∀ s∈Ico (0:ℝ) R,deriv Q s<0)
    (orig : ∀ s∈Ioo v R, DifferentiableAt ℝ β s ∧
      0<1-(x s)^4*(deriv β s)^2 ∧
      Q s=(x s)^3*deriv β s/Real.sqrt (1-(x s)^4*(deriv β s)^2))
    (a L : ℝ) (a₀ : 0<a)
    (budget : ∀ s∈Icc (0:ℝ) cap,a≤(x s)^3 ∧ |Q s|≤L)
    (G : Cov2) (O : Set SpaceTimeModel) (OO : IsOpen O)
    (radial : ∀ z∈O,z 1∈Ioo (-R) R)
    (Γ : Ang → ℝ) (γ : Ang → Matrix (Fin 2) (Fin 2) ℝ) (W Y : Ang → Ang)
    (model : ∀ z∈O,
      let θ := c30rTod5DegenerateNativeAngle z
      G z = c30rTod5DegenerateStationaryPhysicalMatrix (Γ θ) (x (z 1)) (γ θ)
        (c30rTod5DegenerateAngleSlots (W θ)) (c30rTod5DegenerateAngleSlots (Y θ)))
    (jet : ∀ z∈O,MetricJetAt G z ∧ MetricJetAt (fun y => (G y)⁻¹) z ∧ (G z).transpose=G z)
    (nativeAngles : ∀ z∈O, let θ := c30rTod5DegenerateNativeAngle z
      0<Γ θ ∧ 0<(γ θ).det ∧ DifferentiableAt ℝ Γ θ ∧
      DifferentiableAt ℝ (fun y => Real.sqrt (γ y).det) θ ∧
      DifferentiableAt ℝ W θ ∧ DifferentiableAt ℝ Y θ ∧
      fderiv ℝ Γ θ (W θ) = 0 ∧ fderiv ℝ Γ θ (Y θ) = 0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y => Real.sqrt (γ y).det • W y) θ = 0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y => Real.sqrt (γ y).det • Y y) θ = 0) :
    ∃ (q h : ℝ → ℝ),
      ContDiffOn ℝ ∞ h (Ioo (-R) R) ∧
      (∀ s∈Ioo (-R) R,h (-s)=h s) ∧ EqOn h β (Ioo v R) ∧
      (∀ s∈Icc (0:ℝ) cap,|h s-β cap|≤(L/a)*(cap-s)) ∧
      (∀ s∈Ioo (-R) R,
        0<1-(x s)^4*(deriv h s)^2 ∧
        (x s)^3*deriv h s/Real.sqrt (1-(x s)^4*(deriv h s)^2)=q s ∧ deriv q s<0) ∧
      ∀ z∈O,
        let P := fun (ε : ℝ) (y : SpaceTimeModel) (j : Ix3) =>
          if j=0 then ε*deriv h (y 1) else 0
        0<stationaryGraphPressure G (P 1) z ∧
        0<stationaryGraphPressure G (P (-1)) z ∧
        chartVectorDivergence G (stationaryGraphNormalCoord G (P 1)) z<0 ∧
        0<chartVectorDivergence G (stationaryGraphNormalCoord G (P (-1))) z := by
  let μ := fun s : ℝ => (x s)^3
  let ν := fun s : ℝ => (x s)^4
  have μC : ContDiffOn ℝ ∞ μ (Ioo (-R) R) := xC.pow 3
  have νC : ContDiffOn ℝ ∞ ν (Ioo (-R) R) := xC.pow 4
  have μ₀ (s : ℝ) (S : s∈Ioo (-R) R) : 0<μ s := pow_pos (xp s S) 3
  have ν₀ (s : ℝ) (S : s∈Ioo (-R) R) : 0≤ν s := pow_nonneg (xp s S).le 4
  have μE (s : ℝ) (S : s∈Ioo (-R) R) : μ (-s)=μ s := by simp only [μ,xe s S]
  have νE (s : ℝ) (S : s∈Ioo (-R) R) : ν (-s)=ν s := by simp only [ν,xe s S]
  obtain ⟨q,h,hC,hEven,rad,outer,capHeight⟩ :=
    c30rTod5_the_actual_end_power_barrier_extends_across_its_signed_join_without_changing_its_real_outer_height
      R u v ref cap u₀ uv vR refO capO μ ν Q β μC νC QC μ₀ ν₀ μE νE qneg qdec orig a L a₀ budget
  refine ⟨q,h,hC,hEven,outer,capHeight,rad,?_⟩
  intro z Z P
  let θ := c30rTod5DegenerateNativeAngle z
  let r : ℝ := z 1
  let X : SpaceTimeModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix4 => ℝ) 1
  have zr : r∈Ioo (-R) R := radial z Z
  obtain ⟨Γp,γp,ΓD,areaD,WD,YD,ΓW,ΓY,divW,divY⟩ := nativeAngles z Z
  have J : ContDiffAt ℝ ∞ h r := (hC r zr).contDiffAt (isOpen_Ioo.mem_nhds zr)
  have H₁ : ContDiffAt ℝ 1 (fderiv ℝ h) r := J.fderiv_right (by simp [minSmoothness])
  have H₂ : DifferentiableAt ℝ (deriv h) r := by
    let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
    change DifferentiableAt ℝ (ev ∘ fderiv ℝ h) r
    exact ev.differentiableAt.comp r (H₁.differentiableAt (by norm_num))
  have qSlope : deriv q r<0 := (rad r zr).2.2
  have qD : DifferentiableAt ℝ q r := differentiableAt_of_deriv_ne_zero qSlope.ne
  have each (ε : ℝ) (εsq : ε^2=1) :
      0<stationaryGraphPressure G (P ε) z ∧
      chartVectorDivergence G (stationaryGraphNormalCoord G (P ε)) z =
        ε*deriv q r/Real.sqrt (Γ θ) := by
    let b := fun s : ℝ => ε*deriv h s
    have bD : DifferentiableAt ℝ b r := (H₂.hasFDerivAt.const_mul ε).differentiableAt
    have pd (i : Ix3) : DifferentiableAt ℝ (fun y => P ε y i) z := by
      by_cases U : i=0
      · have E : (fun y : SpaceTimeModel => P ε y i) = b ∘ (X : SpaceTimeModel → ℝ) := by
          funext y
          change (if i=0 then b (X y) else 0) = b (X y)
          rw [if_pos U]
        rw [E]
        exact bD.comp z X.differentiableAt
      · simp only [P,U,ite_false]
        exact differentiableAt_const _
    have sq (s : ℝ) : (b s)^2=(deriv h s)^2 := by
      dsimp only [b]
      rw [mul_pow,εsq,one_mul]
    have pressure (y : SpaceTimeModel) (Y₀ : y∈O) :
        let a := c30rTod5DegenerateNativeAngle y
        0<Γ a ∧ 0<(γ a).det ∧ 0<x (y 1) ∧ 0<1-(x (y 1))^4*(b (y 1))^2 := by
      refine ⟨(nativeAngles y Y₀).1,(nativeAngles y Y₀).2.1,xp (y 1) (radial y Y₀),?_⟩
      rw [sq]
      exact (rad (y 1) (radial y Y₀)).1
    have slope (y : SpaceTimeModel) (_ : y∈O) :
        ∀ j,P ε y j=if j=0 then b (y 1) else 0 := fun _ => rfl
    have dq : HasDerivAt (fun s : ℝ => (x s)^3*b s/Real.sqrt (1-(x s)^4*(b s)^2))
        (ε*deriv q r) r := by
      apply (qD.hasDerivAt.const_mul ε).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds zr] with s S
      rw [sq]
      have Jq : (x s)^3*deriv h s/Real.sqrt (1-(x s)^4*(deriv h s)^2)=q s :=
        (rad s S).2.1
      calc
        _=ε*((x s)^3*deriv h s/Real.sqrt (1-(x s)^4*(deriv h s)^2)) := by
          dsimp only [b]
          ring
        _=_ := by rw [Jq]
    obtain ⟨gD,gI,gS⟩ := jet z Z
    have Pread := (c30rTod5_the_original_degenerate_stationary_metric_reads_the_actual_weighted_radial_and_angular_barrier_current
      G (P ε) z (Γ θ) (x r) (b r) (γ θ) (c30rTod5DegenerateAngleSlots (W θ))
      (c30rTod5DegenerateAngleSlots (Y θ)) Γp (xp r zr) γp (model z Z)
      (slope z Z) (pressure z Z).2.2.2).1
    refine ⟨?_,?_⟩
    · rw [Pread]
      exact div_pos (pressure z Z).2.2.2 (mul_pos Γp (sq_pos_of_pos (xp r zr)))
    · exact c30rTod5_the_actual_degenerate_stationary_model_has_the_exact_radial_current_divergence_through_its_real_rounded_join
        G (P ε) O OO z Z Γ γ W Y x b model slope pressure gD gI gS pd θ rfl
        ΓD areaD WD YD ΓW ΓY divW divY (ε*deriv q r) dq
  obtain ⟨p₁,h₁⟩ := each 1 (by norm_num)
  obtain ⟨p₂,h₂⟩ := each (-1) (by norm_num)
  refine ⟨p₁,p₂,?_,?_⟩
  · rw [h₁,one_mul]
    exact div_neg_of_neg_of_pos qSlope (Real.sqrt_pos.2 Γp)
  · rw [h₂,neg_one_mul]
    exact div_pos (neg_pos.mpr qSlope) (Real.sqrt_pos.2 Γp)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_rounded_degenerate_power_height_and_its_negative_are_spacelike_and_have_opposite_strict_physical_curvatures_through_the_join