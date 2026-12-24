import _native_ldh_flux_15.C30RSeatFluxCompatIdenticalFace

/-! The compact-face conormal calculation must use the actual single
projective Maxwell book, not an arbitrary curvature form. Its two
complex coefficients on the original Faraday and Komar pairs are
explicit. This puts the four *physical* zero mixed rows into the
already proved conormal calculation with no free curvature mixing. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9910000

def actualSpinOriginalFiniteFaceComplexTwo (F₀ F₁ : Cov2) (x a b : SpaceTimeModel) : ℂ :=
  Complex.mk (chartB F₀ x a b) (chartB F₁ x a b)

def actualSpinOriginalFiniteFaceProjectiveCurvatureRead
    (F : Ix4→Cov2) (x a b : SpaceTimeModel) (U Φ : ℂ) (q : ℝ) : ℝ :=
  let Z₂ := (-star U)/(2*U)*actualSpinOriginalFiniteFaceComplexTwo (F 2) (F 3) x a b
  let Z₁ := star U*actualSpinOriginalFiniteFaceComplexTwo (F 0) (F 1) x a b-Φ*Z₂
  (-(2*Complex.normSq U/q))*(Z₂.re+(Φ/U).re*Z₁.re+(Φ/U).im*Z₁.im)

def actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients (U Φ : ℂ) (q : ℝ) : Ix4→ℝ :=
  let b : ℂ := (-(2*Complex.normSq U/q):ℝ)
  let f := b*star (Φ/U)*star U
  let k := b*(1-star (Φ/U)*Φ)*((-star U)/(2*U))
  ![f.re,-f.im,k.re,-k.im]

theorem actual_spin_the_true_original_face_projective_curvature_value_is_exactly_the_four_native_physical_form_combination
    (F : Ix4→Cov2) (x a b : SpaceTimeModel) (U Φ : ℂ) (q : ℝ) :
    actualSpinOriginalFiniteFaceProjectiveCurvatureRead F x a b U Φ q=
      ∑ i : Ix4,actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q i*chartB (F i) x a b := by
  let F₀ := actualSpinOriginalFiniteFaceComplexTwo (F 0) (F 1) x a b
  let K₀ := actualSpinOriginalFiniteFaceComplexTwo (F 2) (F 3) x a b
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
  simp only [Complex.add_re,Complex.mul_re,F₀,K₀,actualSpinOriginalFiniteFaceComplexTwo]
  ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

theorem actual_spin_the_same_registered_projective_curvature_has_zero_genuine_conormal_flux_on_the_original_compact_face
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (D : H.OriginalOneSideCornerJetBox p)
    (J : SpaceModel→L[ℝ]SpaceTimeModel) (ℓ : SpaceModel→L[ℝ]ℝ) (X Z : SpaceModel)
    (α δ k : ℝ) (δ₀ : 0<δ) (F : Ix4→Cov2) (U Φ : ℂ) :
    let Y := OriginalCornerTransversePlane D.axis
    let z := extChartAt STModel p p
    let Jlip := fun y : Y=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let S₀ := (fderiv ℝ Jlip 0).range
    let B := chartB (coordTensor H.g p) z
    let T := α • writtenGenerator H.flow p z
    let q := 1+B T T
    let R := actualNativeFiniteFaceRankMetric B T δ 1
    let L := actualNativeFiniteFaceTangentialRank B T 1
    let l := D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0
    let n := D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0
    writtenGenerator H.flow p z∈S₀ → ℓ.ker.map J.toLinearMap=S₀ →
    (∀ (i : Ix4) (a : Y),chartB (F i) z l (fderiv ℝ Jlip 0 a)=0 ∧
      chartB (F i) z n (fderiv ℝ Jlip 0 a)=0) → q≠0 → (∀ a b,B a b=B b a) →
    (∀ w : SpaceModel,w≠0→0<R (J w) (J w)) →
    (∀ w : SpaceModel,R (J X) (J w)=k*R T (J w)) →
    (∀ w : SpaceModel,R (J Z) (J w)=actualSpinOriginalFiniteFaceProjectiveCurvatureRead F z (L (J w)) (L (J X)) U Φ q) → ℓ Z=0 := by
  intro Y z Jlip S₀ B T q R L l n tg E mix qp bs hp px pz
  refine actual_spin_the_same_original_selected_compact_face_mixed_slots_give_the_real_horizontal_zero_normal_curvature_current
    H p D J ℓ X Z α δ 1 k δ₀ F (actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q)
    tg E mix (by simpa only [one_mul] using qp) bs hp px (fun w=>?_)
  exact (pz w).trans (actual_spin_the_true_original_face_projective_curvature_value_is_exactly_the_four_native_physical_form_combination F z (L (J w)) (L (J X)) U Φ q)

#print axioms actual_spin_the_true_original_face_projective_curvature_value_is_exactly_the_four_native_physical_form_combination
#print axioms actual_spin_the_same_registered_projective_curvature_has_zero_genuine_conormal_flux_on_the_original_compact_face
end
end EMClassification.Tod3.SpinEnd
