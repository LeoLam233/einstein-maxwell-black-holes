import TOD4_TOD5_S1_ACTUAL_TWO_NATIVE_WEAK_HEIGHTS_AGREE_WITH_ONLY_THEIR_CONTACTS_INSIDE_THE_SHARED_REAL_TIME_ROOM
import TOD4_TOD5_S1_ACTUAL_SAME_VISIBLE_WEAK_HEIGHT_OVERLAP_EXTENDS_TO_ALL_TRUE_COLLAPSED_FIBRES_IN_THE_SHARED_ROOM_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The same selected old label fixes the center height of
two actual weak charts. Continuity then puts both heights
into their common larger time interval on one open transverse
room. The old-side tests identify them on all positive-gap
fibres, and relative closure extends the agreement to the
same selected edge. The entire labelled contacts agree,
not merely their numerical heights. -/
theorem actualS1_shared_original_centre_height_glues_both_closed_true_weak_contacts_without_common_clipping_roots
    {Q X : Type*} [TopologicalSpace Q] (D : Set Q) (q : Q) (Qd : q∈closure D)
    (P F E : Set X) (PF : Disjoint P F)
    (J K : Set ℝ) (Jo : IsOpen J) (Ko : IsOpen K)
    (f g : ℝ→Q→X) (lo hi lo' hi' s s' : Q→ℝ) (h : ℝ)
    (sc : ContinuousOn s (closure D)) (s'c : ContinuousOn s' (closure D))
    (s₀ : s q=h) (s'₀ : s' q=h) (Jh : h∈J∩K)
    (positive : ∀ᶠ y in 𝓝 q,y∈D→
      lo y<hi y ∧ lo' y<hi' y ∧
      (∀ t∈J,t∈Ioo (lo y) (hi y)↔f t y∈E)∧
      (∀ t∈K,t∈Ioo (lo' y) (hi' y)↔g t y∈E)∧
      s y∈Icc (lo y) (hi y) ∧ s' y∈Icc (lo' y) (hi' y) ∧
      (∀ t∈Ioo (lo y) (hi y),t<s y→f t y∈P)∧
      (∀ t∈Ioo (lo y) (hi y),s y<t→f t y∈F)∧
      (∀ t∈Ioo (lo' y) (hi' y),t<s' y→g t y∈P)∧
      (∀ t∈Ioo (lo' y) (hi' y),s' y<t→g t y∈F))
    (same : ∀ᶠ y in 𝓝 q,y∈closure D→∀ t∈J∩K,f t y=g t y) :
    ∀ᶠ y in 𝓝 q,y∈closure D→s y=s' y ∧ f (s y) y=g (s' y) y := by
  have N : J∩K∈𝓝 h := (Jo.inter Ko).mem_nhds Jh
  have L : ∀ᶠ y in 𝓝 q,y∈closure D→s y∈J∩K := by
    rw [←eventually_nhdsWithin_iff]
    apply (sc q Qd).tendsto.eventually
    rwa [s₀]
  have L' : ∀ᶠ y in 𝓝 q,y∈closure D→s' y∈J∩K := by
    rw [←eventually_nhdsWithin_iff]
    apply (s'c q Qd).tendsto.eventually
    rwa [s'₀]
  have both : ∀ᶠ y in 𝓝 q,(y∈D→
      lo y<hi y ∧ lo' y<hi' y ∧
      (∀ t∈J,t∈Ioo (lo y) (hi y)↔f t y∈E)∧
      (∀ t∈K,t∈Ioo (lo' y) (hi' y)↔g t y∈E)∧
      s y∈Icc (lo y) (hi y) ∧ s' y∈Icc (lo' y) (hi' y) ∧
      (∀ t∈Ioo (lo y) (hi y),t<s y→f t y∈P)∧
      (∀ t∈Ioo (lo y) (hi y),s y<t→f t y∈F)∧
      (∀ t∈Ioo (lo' y) (hi' y),t<s' y→g t y∈P)∧
      (∀ t∈Ioo (lo' y) (hi' y),s' y<t→g t y∈F)) ∧
      (y∈closure D→(∀ t∈J∩K,f t y=g t y)∧s y∈J∩K ∧ s' y∈J∩K) := by
    filter_upwards [positive,same,L,L'] with y A B C C'
    exact ⟨A,fun Y=>⟨B Y,C Y,C' Y⟩⟩
  obtain ⟨W,sub,Wo,qW⟩ := mem_nhds_iff.mp both
  have agree : EqOn s s' ((W∩W)∩D) := by
    intro y Y
    obtain ⟨g₁,g₂,R₁,R₂,S₁,S₂,P₁,F₁,P₂,F₂⟩ := (sub Y.1.1).1 Y.2
    obtain ⟨E',S,S'⟩ := (sub Y.1.1).2 (subset_closure Y.2)
    exact actualS1_same_true_vertical_weak_height_agrees_even_when_only_the_contacts_fit_the_shared_time_room
      P F E PF (fun t=>f t y) (fun t=>g t y) J K Jo Ko
      (lo y) (hi y) (lo' y) (hi' y) (s y) (s' y) g₁ g₂ R₁ R₂ E' S₁ S₂ S S' P₁ F₁ P₂ F₂
  have ext := actualS1_same_native_height_agreement_extends_from_positive_visible_base_to_every_true_collapsed_shared_fibre
    D W W Wo Wo s s' (sc.mono inter_subset_right) (s'c.mono inter_subset_right) agree
  filter_upwards [Wo.eventually_mem qW] with y Y V
  have e : s y=s' y := ext ⟨⟨Y,Y⟩,V⟩
  obtain ⟨e',S,_⟩ := (sub Y).2 V
  exact ⟨e,(e' _ S).trans (congrArg (fun t=>g t y) e)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_shared_original_centre_height_glues_both_closed_true_weak_contacts_without_common_clipping_roots

