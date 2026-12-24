import TOD6_HORIZON_UNIFORM_ELLIPTIC

open Set Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def horizonGeneratorOrthonormalFrameSet
    (K : Set X) (lam tang : X × E → ℝ)
    (B : X → E → E → ℝ) : Set (X × E × E) :=
  {Q | Q.1 ∈ K ∧ lam (Q.1,Q.2.1) = 0 ∧ lam (Q.1,Q.2.2) = 0 ∧
    tang (Q.1,Q.2.1) = 0 ∧ tang (Q.1,Q.2.2) = 0 ∧
    B Q.1 Q.2.1 Q.2.1 = 1 ∧ B Q.1 Q.2.2 Q.2.2 = 1 ∧ B Q.1 Q.2.1 Q.2.2 = 0}

theorem horizon_generator_orthonormal_frame_set_compact
    [T2Space X] {K : Set X} (hK : IsCompact K) (lam tang : X × E → ℝ)
    (B : X → E → E → ℝ)
    (hlam : Continuous lam) (hT : Continuous tang)
    (hB : Continuous (fun Q : X × E × E => B Q.1 Q.2.1 Q.2.2))
    {c : ℝ} (hc : 0 < c)
    (hPos : ∀ x ∈ K, ∀ e, lam (x,e) = 0 → tang (x,e) = 0 → c*‖e‖^2 ≤ B x e e) :
    IsCompact (horizonGeneratorOrthonormalFrameSet K lam tang B) := by
  let π₁ := fun Q : X × E × E => (Q.1,Q.2.1)
  let π₂ := fun Q : X × E × E => (Q.1,Q.2.2)
  have hp₁ : Continuous π₁ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hp₂ : Continuous π₂ := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hb₁ : Continuous (fun Q : X × E × E => B Q.1 Q.2.1 Q.2.1) :=
    hB.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_snd)))
  have hb₂ : Continuous (fun Q : X × E × E => B Q.1 Q.2.2 Q.2.2) :=
    hB.comp (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd)))
  have hCl : IsClosed (horizonGeneratorOrthonormalFrameSet K lam tang B) := by
    unfold horizonGeneratorOrthonormalFrameSet
    exact (hK.isClosed.preimage continuous_fst).inter
      ((isClosed_eq (hlam.comp hp₁) continuous_const).inter
      ((isClosed_eq (hlam.comp hp₂) continuous_const).inter
      ((isClosed_eq (hT.comp hp₁) continuous_const).inter
      ((isClosed_eq (hT.comp hp₂) continuous_const).inter
      ((isClosed_eq hb₁ continuous_const).inter
      ((isClosed_eq hb₂ continuous_const).inter
        (isClosed_eq hB continuous_const)))))))
  have hBound (x : X) (hx : x ∈ K) (e : E) (h₁ : lam (x,e) = 0)
      (h₂ : tang (x,e) = 0) (h₃ : B x e e = 1) : ‖e‖ ≤ max 1 c⁻¹ := by
    by_contra! hn
    have hm : 1 < ‖e‖ := (le_max_left _ _).trans_lt hn
    have hm' : c⁻¹ < ‖e‖ := (le_max_right _ _).trans_lt hn
    have he := hPos x hx e h₁ h₂
    rw [h₃] at he
    have q : 1 < ‖e‖*c := (div_lt_iff₀ hc).mp (by simpa only [one_div] using hm')
    have hmul := mul_nonneg (sub_nonneg.mpr hm.le) (mul_nonneg (norm_nonneg e) hc.le)
    nlinarith only [he,q,hmul]
  apply (hK.prod ((isCompact_closedBall (0:E) (max 1 c⁻¹)).prod
    (isCompact_closedBall (0:E) (max 1 c⁻¹)))).of_isClosed_subset hCl
  intro Q hQ
  refine ⟨hQ.1,?_⟩
  constructor
  · simpa only [mem_closedBall,dist_zero_right] using hBound Q.1 hQ.1 Q.2.1
      hQ.2.1 hQ.2.2.2.1 hQ.2.2.2.2.2.1
  · simpa only [mem_closedBall,dist_zero_right] using hBound Q.1 hQ.1 Q.2.2
      hQ.2.2.1 hQ.2.2.2.2.1 hQ.2.2.2.2.2.2.1

end
end EMClassification
#print axioms EMClassification.horizon_generator_orthonormal_frame_set_compact
