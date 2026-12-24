import _native_ldh_flux_15.C30RSeatFluxFacePhysicalElectric
import _native_ldh_flux_15.C30RSeatFluxMarkedTwoRooms

namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "E" => SpaceTimeModel

private theorem sum_of_original_curvature_coefficients (z:Ix4→ℝ)(U Φ:ℂ)(q:ℝ):
    let Y₂:=(-star U)/(2*U)*Complex.mk (z 2) (z 3)
    let Y₁:=star U*Complex.mk (z 0) (z 1)-Φ*Y₂
    (-(2*Complex.normSq U/q))*(Y₂.re+(Φ/U).re*Y₁.re+(Φ/U).im*Y₁.im)=
      ∑i:Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q i*z i:=by
  let F₀ := Complex.mk (z 0) (z 1)
  let K₀ := Complex.mk (z 2) (z 3)
  let μ := (-star U)/(2*U)
  let c := -(2*Complex.normSq U/q)
  let Z₂ := μ*K₀
  let Z₁ := star U*F₀-Φ*Z₂
  let α := (c:ℂ)*star (Φ/U)*star U
  let β := (c:ℂ)*(1-star (Φ/U)*Φ)*μ
  have C : (c:ℂ)*(Z₂+star (Φ/U)*Z₁)=α*F₀+β*K₀ := by
    dsimp only [α,β,Z₁,Z₂]
    ring
  have A : c*(Z₂.re+(Φ/U).re*Z₁.re+(Φ/U).im*Z₁.im)= (α*F₀+β*K₀).re := by
    calc
      _=((c:ℂ)*(Z₂+star (Φ/U)*Z₁)).re := by
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,
          Complex.star_def,Complex.conj_re,Complex.conj_im]
        ring
      _=_ := congrArg Complex.re C
  have L₀ : actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q 0=α.re := rfl
  have L₁ : actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q 1= -α.im := rfl
  have L₂ : actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q 2=β.re := rfl
  have L₃ : actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q 3= -β.im := rfl
  change c*(Z₂.re+(Φ/U).re*Z₁.re+(Φ/U).im*Z₁.im)=_
  rw [A,Fin.sum_univ_four,L₀,L₁,L₂,L₃]
  simp only [Complex.add_re,Complex.mul_re,F₀,K₀]
  ring

theorem both_actual_projective_four_dimensional_tensors_on_one_original_rank_map_have_the_same_four_form_curvature_and_electric_read
    (U Φ:ℂ)(q:ℝ)(F:Ix4→ChartBilinear)(A:E→L[ℝ]E)(v w:E):
    let z:=fun i=>F i (A v) (A w)
    let μ:=-(star U/(2*U))
    let second:=(knActualBilinearComplexRankReal (F 2) (F 3) A μ,knActualBilinearComplexRankImag (F 2) (F 3) A μ)
    let rawFirst:=(knActualBilinearComplexRankReal (F 0) (F 1) A (star U),knActualBilinearComplexRankImag (F 0) (F 1) A (star U))
    let first:=knActualComplexTwoFormsPlusMultiple rawFirst second (-Φ)
    let Q:=knActualPhysicalCurvatureAndElectricPair (q/(2*Complex.normSq U)) (1-1/U).im (Φ/U) first second
    Q.1 v w=(∑i:Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q i*z i) ∧
      Q.2 v w=trueFinitePairedElectricFormValue U Φ q F (A v) (A w):=by
  intro z μ second rawFirst first Q
  let Y₂:=(-star U)/(2*U)*Complex.mk (z 2) (z 3)
  let Y₁:=star U*Complex.mk (z 0) (z 1)-Φ*Y₂
  have re₂:second.1 v w=Y₂.re:=by
    change μ.re*z 2-μ.im*z 3=_
    simp only [Y₂,μ,←neg_div,Complex.mul_re]
  have im₂:second.2 v w=Y₂.im:=by
    change μ.im*z 2+μ.re*z 3=_
    simp only [Y₂,μ,←neg_div,Complex.mul_im]
    ring
  have re₁:first.1 v w=Y₁.re:=by
    change (star U).re*z 0-(star U).im*z 1+(-Φ).re*second.1 v w-(-Φ).im*second.2 v w=_
    rw [re₂,im₂]
    simp only [Y₁,Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.neg_im]
    ring
  have im₁:first.2 v w=Y₁.im:=by
    change (star U).im*z 0+(star U).re*z 1+(-Φ).im*second.1 v w+(-Φ).re*second.2 v w=_
    rw [re₂,im₂]
    simp only [Y₁,Complex.sub_im,Complex.mul_im,Complex.neg_re,Complex.neg_im]
    ring
  have cur:Q.1 v w=(∑i:Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q i*z i):=by
    change (-(q/(2*Complex.normSq U))⁻¹)*(second.1 v w+(Φ/U).re*first.1 v w+(Φ/U).im*first.2 v w)=_
    rw [inv_div,re₂,re₁,im₁]
    exact sum_of_original_curvature_coefficients z U Φ q
  refine ⟨cur,?_⟩
  change second.2 v w-((1-1/U).im/2)*Q.1 v w=_
  rw [im₂,cur]
  change ((-star U)/(2*U)*Complex.mk (z 2) (z 3)).im-_=_
  simp only [trueFinitePairedElectricFormValue,Complex.mul_im]
  dsimp only [z]
  ring

#print axioms both_actual_projective_four_dimensional_tensors_on_one_original_rank_map_have_the_same_four_form_curvature_and_electric_read
end
end EMClassification.Tod3.C30RSeatFlux
