import TOD2_REALIZATION_ACTUAL_GLOBAL_HYPERBOLICITY_SAME_CAUSAL_HOMEOMORPH_R2
import PHYSICAL_GEOMETRY

/-! Transfer the original finite causal and timelike words by the
actual manifold derivative. An open embedding is consumed here
only through the corresponding map on the same physical cone. -/
namespace EMClassification.ConverseGlue
open Set Function
open scoped Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel X] [ChartedSpace SpaceTimeModel Y]

theorem actual_PH_confined_causal_words_map_by_true_derivative
    (g:MetricField X) (v:(x:X)→TVec x) (G:MetricField Y) (V:(y:Y)→TVec y)
    (f:X→Y) (D:Set X) (E:Set Y) (h:MapsTo f D E)
    (C:ContinuousOn f D) (d:∀x∈D,MDifferentiableAt STModel STModel f x)
    (K:∀x∈D,∀u:TVec x, FutureCausal g v x u→
      FutureCausal G V (f x) (mfderiv STModel STModel f x u)) :
    ∀p q:D,CausalIn g v D p q→CausalIn G V E (⟨f p.val,h p.property⟩) (⟨f q.val,h q.property⟩) := by
  let a:D→E:=fun x=>⟨f x.val,h x.property⟩
  change ∀p q:D,CausalIn g v D p q→CausalIn G V E (a p) (a q)
  have side (p q:D) (H:CausalPieceIn g v D p q):CausalPieceIn G V E (a p) (a q) := by
    obtain ⟨c,c₀,c₁,M,Cc,W⟩:=H
    refine ⟨f∘c,congrArg f c₀,congrArg f c₁,h.comp M,C.comp Cc M,?_⟩
    intro t ht
    obtain ⟨D₀,H₀⟩:=W t ht
    have p₀:c t∈D:=M (Ioo_subset_Icc_self ht)
    have Df:=d (c t) p₀
    have q : velocity (f∘c) t=mfderiv STModel STModel f (c t) (velocity c t) :=
      mfderiv_comp_apply t Df D₀ (show TangentSpace RModel t from (1:ℝ))
    exact ⟨Df.comp t D₀,q.symm ▸ K (c t) p₀ (velocity c t) H₀⟩
  intro p q R
  induction R with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ R ih => exact ih.tail (side a b R)

theorem actual_PH_timelike_words_map_by_true_derivative
    (g:MetricField X) (v:(x:X)→TVec x) (G:MetricField Y) (V:(y:Y)→TVec y)
    (f:X→Y) (C:Continuous f) (d:∀x,MDifferentiableAt STModel STModel f x)
    (K:∀x,∀u:TVec x, FutureTimelike g v x u→
      FutureTimelike G V (f x) (mfderiv STModel STModel f x u)) :
    ∀p q:X,Chronological g v p q→Chronological G V (f p) (f q) := by
  have side (p q:X) (H:TimelikePiece g v p q):TimelikePiece G V (f p) (f q) := by
    obtain ⟨c,c₀,c₁,Cc,W⟩:=H
    refine ⟨f∘c,congrArg f c₀,congrArg f c₁,C.comp_continuousOn Cc,?_⟩
    intro t ht
    obtain ⟨D₀,H₀⟩:=W t ht
    have Df:=d (c t)
    have q : velocity (f∘c) t=mfderiv STModel STModel f (c t) (velocity c t) :=
      mfderiv_comp_apply t Df D₀ (show TangentSpace RModel t from (1:ℝ))
    exact ⟨Df.comp t D₀,q.symm ▸ K (c t) (velocity c t) H₀⟩
  intro p q R
  induction R with
  | single R => exact Relation.TransGen.single (side _ _ R)
  | tail _ R ih => exact ih.tail (side _ _ R)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_PH_confined_causal_words_map_by_true_derivative
#print axioms EMClassification.ConverseGlue.actual_PH_timelike_words_map_by_true_derivative
