import TOD6_HORIZON_GENERATOR_ACTUAL_STRICT_JET_REPARAM_GERM_R2
import Mathlib.Topology.Piecewise

open Set Filter Function
open scoped Manifold Topology
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

structure ClassificationInput.OriginalPiecewiseStrictPath
    (H : ClassificationInput (M:=M) (S:=S)) (p q : H.outside) where
  c : ℝ → M
  start : c 0 = p.val
  finish : c 1 = q.val
  continuousOn : ContinuousOn c (Icc (0:ℝ) 1)
  inDOC : MapsTo c (Icc (0:ℝ) 1) H.outside
  joints : Finset ℝ
  strict_jet : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ joints →
    MDifferentiableAt RModel STModel c t ∧
      FutureTimelike H.g H.timeDirection (c t) (velocity c t)

namespace ClassificationInput.OriginalPiecewiseStrictPath
variable {H : ClassificationInput (M:=M) (S:=S)} {p q r : H.outside}

/-- Concatenate the actual timelike jets, recording the exact finite
    set where no derivative was imposed in the original path. -/
theorem join (P : H.OriginalPiecewiseStrictPath p q) (Q : H.OriginalPiecewiseStrictPath q r) :
    Nonempty (H.OriginalPiecewiseStrictPath p r) := by
  classical
  let α := fun t : ℝ => 2*t
  let β := fun t : ℝ => 2*t-1
  let c := fun t => if t < (1/2:ℝ) then P.c (α t) else Q.c (β t)
  let K : Finset ℝ := insert (1/2:ℝ)
    ((P.joints.image (fun s => s/2)) ∪ (Q.joints.image (fun s => (s+1)/2)))
  have hα (t : ℝ) : HasDerivAt α 2 t := by
    simpa [α] using (hasDerivAt_id' t).const_mul (2:ℝ)
  have hβ (t : ℝ) : HasDerivAt β 2 t := by
    simpa [β,α] using (hα t).sub_const 1
  have hLC : ContinuousOn (P.c ∘ α) (Icc (0:ℝ) 1 ∩ Iic (1/2)) :=
    P.continuousOn.comp (continuous_iff_continuousAt.mpr (fun t => (hα t).continuousAt)).continuousOn
      (fun t ht => ⟨by dsimp only [α]; linarith [ht.1.1],by dsimp only [α]; linarith [show t ≤ (1/2:ℝ) from ht.2]⟩)
  have hRC : ContinuousOn (Q.c ∘ β) (Icc (0:ℝ) 1 ∩ Ici (1/2)) :=
    Q.continuousOn.comp (continuous_iff_continuousAt.mpr (fun t => (hβ t).continuousAt)).continuousOn
      (fun t ht => ⟨by dsimp only [β]; linarith [show (1/2:ℝ) ≤ t from ht.2],by dsimp only [β]; linarith [ht.1.2]⟩)
  have hset : {t : ℝ | t < (1/2:ℝ)} = Iio (1/2) := rfl
  have hset' : {t : ℝ | ¬t < (1/2:ℝ)} = Ici (1/2) := by ext t; simp
  have hC : ContinuousOn c (Icc (0:ℝ) 1) := by
    apply ContinuousOn.if (f := P.c ∘ α) (g := Q.c ∘ β)
    · intro t ht
      rw [hset,frontier_Iio] at ht
      have he : t = (1/2:ℝ) := ht.2
      subst t
      simpa [α,β] using P.finish.trans Q.start.symm
    · rwa [hset,closure_Iio]
    · rwa [hset',isClosed_Ici.closure_eq]
  refine ⟨⟨c,?_,?_,hC,?_,K,?_⟩⟩
  · simpa [c,α] using P.start
  · norm_num [c,β]
    exact Q.finish
  · intro t ht
    by_cases h : t < (1/2:ℝ)
    · simp only [c,ite_eq_left h]
      exact P.inDOC ⟨by dsimp only [α]; linarith [ht.1],by dsimp only [α]; linarith⟩
    · simp only [c,ite_eq_right h]
      exact Q.inDOC ⟨by dsimp only [β]; linarith [not_lt.mp h],by dsimp only [β]; linarith [ht.2]⟩
  · intro t ht hk
    have hmid : t ≠ (1/2:ℝ) := fun h => hk (Finset.mem_insert.mpr (Or.inl h))
    rcases lt_or_gt_of_ne hmid with h|h
    · have hmem : α t ∈ Ioo (0:ℝ) 1 := ⟨by dsimp only [α]; linarith [ht.1],by dsimp only [α]; linarith⟩
      have hcut : α t ∉ P.joints := by
        intro hf
        exact hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨α t,hf,by dsimp only [α]; ring⟩))))
      obtain ⟨hmd,hv⟩ := P.strict_jet (α t) hmem hcut
      have hEq : c =ᶠ[𝓝 t] P.c ∘ α := by
        filter_upwards [Iio_mem_nhds h] with s hs
        simp only [c,comp_apply,ite_eq_left (show s < (1/2:ℝ) from hs)]
      exact horizon_actual_timelike_jet_congr_germ H.g H.timeDirection c (P.c ∘ α) t hEq
        (horizon_actual_timelike_positive_reparametrization_at H.g H.timeDirection P.c α t 2 (hα t)
          (by norm_num) hmd hv)
    · have hmem : β t ∈ Ioo (0:ℝ) 1 := ⟨by dsimp only [β]; linarith,by dsimp only [β]; linarith [ht.2]⟩
      have hcut : β t ∉ Q.joints := by
        intro hf
        exact hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨β t,hf,by dsimp only [β]; ring⟩))))
      obtain ⟨hmd,hv⟩ := Q.strict_jet (β t) hmem hcut
      have hEq : c =ᶠ[𝓝 t] Q.c ∘ β := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        simp only [c,comp_apply,ite_eq_right (not_lt_of_ge (show (1/2:ℝ) < s from hs).le)]
      exact horizon_actual_timelike_jet_congr_germ H.g H.timeDirection c (Q.c ∘ β) t hEq
        (horizon_actual_timelike_positive_reparametrization_at H.g H.timeDirection Q.c β t 2 (hβ t)
          (by norm_num) hmd hv)

theorem of_chain (h : Relation.TransGen H.HorizonStrictPieceIn p q) :
    Nonempty (H.OriginalPiecewiseStrictPath p q) := by
  induction h with
  | single h =>
    obtain ⟨c,h₀,h₁,hC,hIn,hD⟩ := h
    exact ⟨⟨c,h₀,h₁,hC,hIn,∅,fun t ht _ => hD t ht⟩⟩
  | tail _ h ih =>
    obtain ⟨P⟩ := ih
    obtain ⟨c,h₀,h₁,hC,hIn,hD⟩ := h
    exact P.join ⟨c,h₀,h₁,hC,hIn,∅,fun t ht _ => hD t ht⟩

end ClassificationInput.OriginalPiecewiseStrictPath
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalPiecewiseStrictPath.join
#print axioms EMClassification.ClassificationInput.OriginalPiecewiseStrictPath.of_chain