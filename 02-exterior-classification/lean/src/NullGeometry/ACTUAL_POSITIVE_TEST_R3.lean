import TOD6_ACTUAL_DISTRIBUTION_LOCALITY_R4
import TOD6_ACTUAL_CUTOFF_COMPACT_SET_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

omit [ChartedSpace SpaceTimeModel M] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [MeasurableSpace M] [BorelSpace M] in
theorem nullArea_test_bound {f : M → ℝ} (hf : Continuous f) (hK : HasCompactSupport f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, |f x| ≤ C := by
  have hCompact : IsCompact ((fun x => |f x|) '' tsupport f) := hK.image hf.abs
  obtain ⟨C,hC⟩ := hCompact.bddAbove
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · have hz : f x = 0 := by by_contra h; exact hx (subset_closure h)
    rw [hz,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

omit [ChartedSpace SpaceTimeModel M] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [MeasurableSpace M] [BorelSpace M] in
theorem nullArea_test_const_mul_tsupport (f : M → ℝ) (c : ℝ) :
    tsupport (fun x => c*f x) ⊆ tsupport f :=
  closure_minimal (fun _ h => subset_closure (fun hz => h (by simp [hz]))) isClosed_closure

omit [ChartedSpace SpaceTimeModel M] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [MeasurableSpace M] [BorelSpace M] in
theorem nullArea_test_const_mul_compact {f : M → ℝ} (hK : HasCompactSupport f) (c : ℝ) :
    HasCompactSupport (fun x => c*f x) :=
  hK.of_isClosed_subset isClosed_closure
    (nullArea_test_const_mul_tsupport f c)

omit [ChartedSpace SpaceTimeModel M] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [MeasurableSpace M] [BorelSpace M] in
theorem nullArea_test_add_tsupport (f g : M → ℝ) :
    tsupport (fun x => f x+g x) ⊆ tsupport f ∪ tsupport g := by
  apply closure_minimal _ (isClosed_closure.union isClosed_closure)
  intro x hx
  by_contra hn
  have hf : f x = 0 := by by_contra h; exact hn (Or.inl (subset_closure h))
  have hg : g x = 0 := by by_contra h; exact hn (Or.inr (subset_closure h))
  exact hx (by change f x+g x = 0; rw [hf,hg,zero_add])

theorem actualNullAreaDistribution_nonnegative_scaled (P : Set M) {V : Set M}
    (hPos : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → (∀ x, φ x ∈ Icc (0:ℝ) 1) → 0 ≤ H.actualNullAreaDistribution P φ)
    {f : M → ℝ} (hf : ContMDiff STModel 𝓘(ℝ) ∞ f) (hK : HasCompactSupport f)
    (hSupp : tsupport f ⊆ V) (h0 : ∀ x, 0 ≤ f x) : 0 ≤ H.actualNullAreaDistribution P f := by
  obtain ⟨C,hC,hB⟩ := nullArea_test_bound hf.continuous hK
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hn := hPos (fun x => C⁻¹ * f x) (contMDiff_const.mul hf)
    (nullArea_test_const_mul_compact hK C⁻¹)
    ((nullArea_test_const_mul_tsupport f C⁻¹).trans hSupp) (fun x => by
      refine ⟨mul_nonneg (inv_nonneg.mpr hc.le) (h0 x),?_⟩
      rw [mul_comm,← div_eq_mul_inv,div_le_one hc]
      simpa only [abs_of_nonneg (h0 x)] using hB x)
  rw [H.actualNullAreaDistribution_const_mul P hf C⁻¹] at hn
  exact nonneg_of_mul_nonneg_right hn (inv_pos.mpr hc)

theorem actualNullAreaSupport_positive_test {P V O : Set M}
    (hPos : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → (∀ x, φ x ∈ Icc (0:ℝ) 1) → 0 ≤ H.actualNullAreaDistribution P φ)
    (hO : IsOpen O) (hOV : O ⊆ V) {x : M} (hx : x ∈ H.actualNullAreaSupport P V)
    (hxO : x ∈ O) :
    ∃ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ O ∧ (∀ y, φ y ∈ Icc (0:ℝ) 1) ∧
      0 < H.actualNullAreaDistribution P φ := by
  obtain ⟨f,hf,hK,hFO,hNe⟩ := H.actualNullAreaSupport_nonzero_test hO hOV hx hxO
  obtain ⟨φ,hφ,hφK,hφO,hφ1,hφI⟩ := H.actualSmoothCutoff_onCompact hK hO hFO
  obtain ⟨C,hC,hB⟩ := nullArea_test_bound hf.continuous hK
  have hDom (y : M) : |f y| ≤ C * φ y := by
    by_cases hy : f y = 0
    · rw [hy,abs_zero]
      exact mul_nonneg (zero_le_one.trans hC) (hφI y).1
    · rw [show φ y = 1 from hφ1 (subset_closure hy),mul_one]
      exact hB y
  have hp (c : ℝ) (hs : |c| ≤ 1) :
      0 ≤ C * H.actualNullAreaDistribution P φ + c * H.actualNullAreaDistribution P f := by
    have ht := H.actualNullAreaDistribution_nonnegative_scaled P hPos
      (f:=fun y => C*φ y + c*f y) ((contMDiff_const.mul hφ).add (contMDiff_const.mul hf))
      ((nullArea_test_const_mul_compact hφK C).add (nullArea_test_const_mul_compact hK c))
      ((nullArea_test_add_tsupport (fun y => C*φ y) (fun y => c*f y)).trans
        (union_subset ((nullArea_test_const_mul_tsupport φ C).trans (hφO.trans hOV))
          ((nullArea_test_const_mul_tsupport f c).trans (hFO.trans hOV))))
      (fun y => by
        have hb : |c*f y| ≤ |f y| := by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hs
        have hh := neg_abs_le (c*f y)
        change 0 ≤ C*φ y + c*f y
        linarith only [hb,hh,hDom y])
    have hAdd : H.actualNullAreaDistribution P (fun y => C*φ y + c*f y) =
        H.actualNullAreaDistribution P (fun y => C*φ y) + H.actualNullAreaDistribution P (fun y => c*f y) :=
      H.actualNullAreaDistribution_add P (f:=fun y => C*φ y) (g:=fun y => c*f y)
        (contMDiff_const.mul hφ) (contMDiff_const.mul hf)
        (nullArea_test_const_mul_compact hφK C) (nullArea_test_const_mul_compact hK c)
    rw [hAdd,H.actualNullAreaDistribution_const_mul P hφ C,H.actualNullAreaDistribution_const_mul P hf c] at ht
    exact ht
  refine ⟨φ,hφ,hφK,hφO,hφI,?_⟩
  by_contra h
  have hφz := le_antisymm (le_of_not_gt h) (hPos φ hφ hφK (hφO.trans hOV) hφI)
  have hA := hp 1 (by norm_num)
  have hB' := hp (-1) (by norm_num)
  rw [hφz,mul_zero,zero_add,one_mul] at hA
  rw [hφz,mul_zero,zero_add,neg_one_mul] at hB'
  exact hNe (by linarith only [hA,hB'])

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_nonnegative_scaled
#print axioms EMClassification.ClassificationInput.actualNullAreaSupport_positive_test
