import TOD4_GRAPH_ACTUAL_ODD_FACE_CUTOFF_R2
import TOD4_GRAPH_ACTUAL_ODD_FACE_SIGNED_INTEGRAL_R3
import TOD4_SCHAUDER_ACTUAL_CUTOFF_THREE_HOLDER_R2
import integration_tod3.SpinActualWeakDerivative

/-! The cut odd test has a uniform true derivative bound,
even on the vanishing face strip. The derivative falls on
the actual product χ_ε(ψ−ψ∘J). -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphFaceOddTest (ψ : SpaceModel→ℝ) : SpaceModel→ℝ :=
  fun x=>ψ x-ψ (actualGraphFaceReflect x)

def actualGraphFaceCutOddTest (ψ : SpaceModel→ℝ) (ε : ℝ) : SpaceModel→ℝ :=
  fun x=>actualGraphFaceHalfSwitch ε x*actualGraphFaceOddTest ψ x

theorem actualGraphFaceOddTest_compact_smooth
    (ψ : SpaceModel→ℝ) (c : ContDiff ℝ ∞ ψ) (h : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (actualGraphFaceOddTest ψ) ∧ HasCompactSupport (actualGraphFaceOddTest ψ) := by
  let J := actualGraphFaceReflect.toContinuousLinearEquiv
  have hJ : HasCompactSupport (ψ∘J) := by
    have s : tsupport (ψ∘J)⊆J.symm '' tsupport ψ := by
      apply closure_minimal _ (J.toHomeomorph.symm.isClosedMap _ (isClosed_tsupport ψ))
      intro x hx
      exact ⟨J x,subset_tsupport ψ hx,J.symm_apply_apply x⟩
    exact (h.image J.symm.continuous).of_isClosed_subset isClosed_closure s
  exact ⟨c.sub (c.comp J.contDiff),h.sub hJ⟩

theorem actualGraphFace_cutOddTest_local_support
    (W : Set SpaceModel) (hW : IsClosed W) (J : MapsTo actualGraphFaceReflect W W)
    (ψ : SpaceModel→ℝ) (s : tsupport ψ⊆W)
    (ε : ℝ) (ε₀ : 0<ε) :
    tsupport (actualGraphFaceCutOddTest ψ ε)⊆W ∩ actualGraphFaceHalf := by
  have S : tsupport (actualGraphFaceOddTest ψ)⊆W := by
    apply closure_minimal _ hW
    intro x hx
    by_contra h
    have j : actualGraphFaceReflect x∉W := by
      intro t
      have y := J t
      rw [actualGraphFaceReflect_involutive x] at y
      exact h y
    exact hx (by
      change ψ x-ψ (actualGraphFaceReflect x)=0
      rw [image_eq_zero_of_notMem_tsupport (fun p=>h (s p)),
        image_eq_zero_of_notMem_tsupport (fun p=>j (s p)),sub_self])
  have A : tsupport (actualGraphFaceCutOddTest ψ ε)⊆
      tsupport (actualGraphFaceHalfSwitch ε) ∩ tsupport (actualGraphFaceOddTest ψ) := by
    apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
    intro x hx
    constructor
    · by_contra h
      exact hx (by
        change actualGraphFaceHalfSwitch ε x*actualGraphFaceOddTest ψ x=0
        rw [image_eq_zero_of_notMem_tsupport h,zero_mul])
    · by_contra h
      exact hx (by
        change actualGraphFaceHalfSwitch ε x*actualGraphFaceOddTest ψ x=0
        rw [image_eq_zero_of_notMem_tsupport h,mul_zero])
  intro x hx
  exact ⟨S (A hx).2,ε₀.trans_le (actualGraphFaceHalfSwitch_support_half_gt ε ε₀ (A hx).1)⟩

set_option maxHeartbeats 1250000 in
theorem actualGraphFace_cutOddTest_common_true_price
    (ψ : SpaceModel→ℝ) (c : ContDiff ℝ ∞ ψ) (h : HasCompactSupport ψ) :
    ∃ B≥0,∀ (ε : ℝ),0<ε→∀ x,
      |actualGraphFaceCutOddTest ψ ε x|≤B ∧
      ∀ j,|chartDirectional (endUnitAxis j) (actualGraphFaceCutOddTest ψ ε) x|≤B := by
  let q := actualGraphFaceOddTest ψ
  obtain ⟨qC,qK⟩ := actualGraphFaceOddTest_compact_smooth ψ c h
  obtain ⟨L,Lc⟩ := graphActual_compactSmooth_global_lipschitz ψ (c.of_le (by simp)) h
  obtain ⟨C₀,C₀n,C₀b⟩ := actualGraph_compact_smooth_real_bound q qC.continuous qK
  have grad (j : Ix3) := actualGraph_compact_smooth_real_bound
    (graphDir (endUnitAxis j) q) (graphDir_smooth q _ qC).continuous (graphDir_compact q _ qK)
  choose m mn mb using grad
  obtain ⟨K,HK,KB⟩ := horizon_transition_deriv_bounded
  let B := C₀+(∑ j : Ix3,m j)+4*(L:ℝ)*K
  have Mn : 0≤∑ j : Ix3,m j := Finset.sum_nonneg (fun j _=>mn j)
  have Bn : 0≤B := by dsimp [B]; positivity
  refine ⟨B,Bn,?_⟩
  intro ε ε₀ x
  let χ := actualGraphFaceHalfSwitch ε
  have χB := actualGraphFaceHalfSwitch_has_bound ε x
  refine ⟨?_,?_⟩
  · change |χ x*q x|≤B
    rw [abs_mul,abs_of_nonneg χB.1]
    exact ((mul_le_mul χB.2 (C₀b x) (abs_nonneg _) zero_le_one).trans_eq (one_mul C₀)).trans
      (by dsimp only [B]; nlinarith only [Mn,mul_nonneg L.coe_nonneg HK.le])
  · intro j
    have hd : DifferentiableAt ℝ χ x := (actualGraphFaceHalfSwitch_smooth ε).differentiable (by simp) x
    have qd : DifferentiableAt ℝ q x := qC.differentiable (by simp) x
    change |fderiv ℝ (χ*q) x (endUnitAxis j)|≤B
    rw [fderiv_mul hd qd,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
    have R : |χ x*fderiv ℝ q x (endUnitAxis j)|≤m j := by
      rw [abs_mul,abs_of_nonneg χB.1]
      exact (mul_le_mul χB.2 (mb j x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have S : |q x*fderiv ℝ χ x (endUnitAxis j)|≤4*(L:ℝ)*K := by
      have H := actualGraphFaceHalfSwitch_deriv_support_and_price_with ε ε₀ K HK.le KB
      by_cases hx : x 0<ε ∨ 2*ε<x 0
      · rw [(H x j).2 hx,mul_zero,abs_zero]
        positivity
      · push Not at hx
        have hs : |x 0|≤2*ε := by rw [abs_of_pos (ε₀.trans_le hx.1)]; exact hx.2
        have Q := actualGraphFace_odd_test_linear_strip_price ψ L Lc x ε ε₀ hs
        have Q' : |q x|/ε≤4*(L:ℝ) := Q
        rw [abs_mul]
        have h' := (H x j).1
        calc
          _ ≤ |q x| * (K/ε) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
          _ = (|q x|/ε)*K := by ring
          _ ≤ 4*(L:ℝ)*K := mul_le_mul_of_nonneg_right Q' HK.le
    have jB : m j≤∑ i : Ix3,m i := Finset.single_le_sum (fun i _=>mn i) (Finset.mem_univ j)
    exact ((abs_add_le _ _).trans (add_le_add R S)).trans (by dsimp only [B]; linarith only [jB,C₀n])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFaceOddTest_compact_smooth
#print axioms EMClassification.Tod4.actualGraphFace_cutOddTest_local_support
#print axioms EMClassification.Tod4.actualGraphFace_cutOddTest_common_true_price