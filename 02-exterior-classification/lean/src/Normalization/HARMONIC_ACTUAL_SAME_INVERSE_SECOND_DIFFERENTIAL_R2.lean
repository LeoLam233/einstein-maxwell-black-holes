import TOD2_NORM_HARMONIC_ACTUAL_SAME_INVERSE_FIRST_PRICE_R2
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "CL" => (SpaceTimeModel→L[ℝ]SpaceTimeModel)

theorem norm_actual_same_inverse_second_jet_chain
    (U J:X→X) (V:Set X) (o:IsOpen V) (x:X) (Xx:x∈V)
    (SU:ContDiff ℝ 2 U) (SJ:ContDiffOn ℝ 2 J V)
    (I:∀z∈V,J z+U (J z)=z) (w:X) :
    let A:=fderiv ℝ U (J x)
    let C:=fderiv ℝ J x
    let B:=fderiv ℝ (fderiv ℝ J) x w
    let D:=fderiv ℝ (fderiv ℝ U) (J x) (C w)
    B+A.comp B+D.comp C=0 := by
  intro A C B D
  let a:=fun z=>fderiv ℝ U (J z)
  let c:=fderiv ℝ J
  let e:=fun z=>c z+(a z).comp (c z)
  have E (z:X) (Z:z∈V) : e z=ContinuousLinearMap.id ℝ X := by
    let F:=fun y:X=>y+U y
    let L:=ContinuousLinearMap.id ℝ X+a z
    have U₀ : DifferentiableAt ℝ U (J z) := SU.differentiable (by decide) _
    have J₀ : DifferentiableAt ℝ J z := ((SJ z Z).contDiffAt (o.mem_nhds Z)).differentiableAt (by decide)
    have dF : HasFDerivAt F L (J z) := (hasFDerivAt_id (𝕜:=ℝ) (J z)).add U₀.hasFDerivAt
    have H := dF.comp z J₀.hasFDerivAt
    have Loc : (id:X→X)=ᶠ[𝓝 z] F ∘ J := (o.eventually_mem Z).mono (fun y Y=>(I y Y).symm)
    have A₀ := (H.congr_of_eventuallyEq Loc).unique (hasFDerivAt_id (𝕜:=ℝ) z)
    apply ContinuousLinearMap.ext
    intro w
    exact congrArg (fun L:CL=>L w) A₀
  have DJ : ContDiffAt ℝ 2 J x := (SJ x Xx).contDiffAt (o.mem_nhds Xx)
  have JA : DifferentiableAt ℝ J x := DJ.differentiableAt (by decide)
  have CC : DifferentiableAt ℝ c x :=
    (DJ.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have U₂ : DifferentiableAt ℝ (fderiv ℝ U) (J x) :=
    (SU.contDiffAt.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have KA := U₂.hasFDerivAt.comp x JA.hasFDerivAt
  have G := CC.hasFDerivAt.add (KA.clm_comp CC.hasFDerivAt)
  have F₀ : (fun _:X=>ContinuousLinearMap.id ℝ X)=ᶠ[𝓝 x] e :=
    (o.eventually_mem Xx).mono (fun z Z=>(E z Z).symm)
  have F₁ := (G.congr_of_eventuallyEq F₀).unique
    (hasFDerivAt_const (c:=ContinuousLinearMap.id ℝ X) x)
  have F₂ := congrArg (fun H:X→L[ℝ]CL=>H w) F₁
  have F₃ : B+(A.comp B+D.comp C)=0 := F₂
  rwa [←add_assoc] at F₃

theorem norm_actual_same_inverse_second_differential_bound
    (U J:X→X) (V:Set X) (o:IsOpen V) (x:X) (Xx:x∈V)
    (SU:ContDiff ℝ 2 U) (SJ:ContDiffOn ℝ 2 J V)
    (I:∀z∈V,J z+U (J z)=z) (q:ℝ)
    (Q:‖fderiv ℝ U (J x)‖≤q) (q1:q<1) :
      ‖fderiv ℝ (fderiv ℝ J) x‖≤‖fderiv ℝ (fderiv ℝ U) (J x)‖/(1-q)^3 := by
  let A:=fderiv ℝ U (J x)
  let C:=fderiv ℝ J x
  let B:=fderiv ℝ (fderiv ℝ J) x
  let D:=fderiv ℝ (fderiv ℝ U) (J x)
  let a:=1-q
  have a0 : 0<a := sub_pos.mpr q1
  have C₀ : ‖C‖≤a⁻¹ :=
    (norm_actual_same_small_written_inverse_first_differential_price U J V o x Xx
      (SU.differentiable (by decide) _) (((SJ x Xx).contDiffAt (o.mem_nhds Xx)).differentiableAt (by decide))
      I q Q q1).2.1
  change ‖B‖≤‖D‖/a^3
  have QD : 0≤‖D‖/a^3 := div_nonneg (norm_nonneg D) (pow_nonneg a0.le 3)
  apply B.opNorm_le_bound QD
  intro w
  have E : B w+A.comp (B w)+(D (C w)).comp C=0 :=
    norm_actual_same_inverse_second_jet_chain U J V o x Xx SU SJ I w
  have E' : B w= -(A.comp (B w))-((D (C w)).comp C) := by
    calc
      B w=(B w+A.comp (B w)+(D (C w)).comp C)-A.comp (B w)-(D (C w)).comp C := by abel
      _=_ := by rw [E]; abel
  have B₁ : ‖A.comp (B w)‖≤q*‖B w‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right Q (norm_nonneg _))
  have D₁ : ‖(D (C w)).comp C‖≤a⁻¹^2*‖D‖*‖w‖ := by
    have Z₁ := (C.le_opNorm w).trans (mul_le_mul_of_nonneg_right C₀ (norm_nonneg w))
    have Z₂ := (D.le_opNorm (C w)).trans (mul_le_mul_of_nonneg_left Z₁ (norm_nonneg D))
    calc
      _≤‖D (C w)‖*‖C‖:=ContinuousLinearMap.opNorm_comp_le _ _
      _≤(‖D‖*(a⁻¹*‖w‖))*a⁻¹ := mul_le_mul Z₂ C₀ (norm_nonneg _) (by positivity)
      _=_ := by ring
  have B₂ : ‖B w‖≤q*‖B w‖+a⁻¹^2*‖D‖*‖w‖ := by
    calc
       _=‖-(A.comp (B w))-(D (C w)).comp C‖ := congrArg norm E'
       _≤‖-(A.comp (B w))‖+‖(D (C w)).comp C‖:=norm_sub_le _ _
       _≤_ := by rw [norm_neg]; exact add_le_add B₁ D₁
  have B₃ : ‖B w‖≤a⁻¹^2*‖D‖*‖w‖/a := by
    apply (le_div_iff₀ a0).mpr
    unfold a
    nlinarith only [B₂]
  refine B₃.trans_eq ?_
  field_simp [a0.ne']

end
end EMClassification
#print axioms EMClassification.norm_actual_same_inverse_second_jet_chain
#print axioms EMClassification.norm_actual_same_inverse_second_differential_bound
