import TOD6_OTHER_END_ACTUAL_SCREEN_PROPAGATES_ARBITRARY_START
open Set Function Filter
open scoped Manifold Topology
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside} {R : ℝ}

theorem GoodSphere.other_end_initial_variation_on_any_actual_sphere_time
    (h : H.GoodSphere R) (t : ℝ)
    (L : ActualEndUnitSphere → actualPathClassCover x₀) (hL : Continuous L)
    (he : ∀ a, H.coverPoint x₀ (L a) = H.tailSweep (t,R • a.val))
    (a : ActualEndUnitSphere) (k : SpaceTimeModel)
    (hk : H.g (H.coverPoint x₀ (L a)) k k = 0)
    (hn : ∀ w, inner ℝ a.val w = 0 →
      H.g (H.coverPoint x₀ (L a)) k (H.tailSpatial t (R • a.val) w) = 0)
    (hβ : H.g (H.coverPoint x₀ (L a)) k (H.tailSpatial t (R • a.val) a.val) < 0) :
    otherEndScreenArrival (H:=H) (range L) (L a) k := by
  obtain ⟨v,w,hv,hw,hvn,hwn,hS⟩ :=
    (h.translated_frame a t _ (he a)).screen a k hn
  obtain ⟨W,c,hc,hIn,hW,_⟩ := h.lifted_boundary t L hL he a k hk hn hβ.ne v hvn hv
  obtain ⟨Z,d,hd,hIn',hZ,_⟩ := h.lifted_boundary t L hL he a k hk hn hβ.ne w hwn hw
  have hin (b : ℝ → actualPathClassCover x₀) (hb : ∀ s, b s ∈ range L) :
      otherEndScreenIncoming (H:=H) (range L) b :=
    Eventually.of_forall fun s => ⟨b s,hb s,Or.inl rfl⟩
  exact ⟨_,_,W,Z,c,d,hS,hc,hd,hin c hIn,hin d hIn',add_pos (hW hβ) (hZ hβ)⟩

theorem GoodSphere.other_end_final_variation_on_any_actual_sphere_time
    (h : H.GoodSphere R) (t : ℝ)
    (L : ActualEndUnitSphere → actualPathClassCover x₀) (hL : Continuous L)
    (he : ∀ a, H.coverPoint x₀ (L a) = H.tailSweep (t,R • a.val))
    (a : ActualEndUnitSphere) (k : SpaceTimeModel)
    (hk : H.g (H.coverPoint x₀ (L a)) k k = 0)
    (hn : ∀ w, inner ℝ a.val w = 0 →
      H.g (H.coverPoint x₀ (L a)) k (H.tailSpatial t (R • a.val) w) = 0)
    (hβ : 0 < H.g (H.coverPoint x₀ (L a)) k (H.tailSpatial t (R • a.val) a.val))
    (X : SpaceTimeModel) (hX : H.g (H.coverPoint x₀ (L a)) k X = 0)
    (hUnit : H.g (H.coverPoint x₀ (L a)) X X = 1) :
    ∃ (r : ℝ) (W : SpaceTimeModel) (u : ℝ → actualPathClassCover x₀),
      H.CoverJet2 x₀ (L a) (X+r • k) W u ∧ (∀ s, u s ∈ range L) ∧
      H.g (H.coverPoint x₀ (L a)) k W < 0 := by
  obtain ⟨r,w,hw,hwn,heq⟩ := (h.translated_frame a t _ (he a)).meet a k X
    hk hn hβ.ne' hX hUnit
  obtain ⟨W,u,hj,hr,_,hw'⟩ := h.lifted_boundary t L hL he a k hk hn hβ.ne' w hwn hw
  refine ⟨r,W,u,?_,hr,hw' hβ⟩
  rw [heq]
  exact hj

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.GoodSphere.other_end_initial_variation_on_any_actual_sphere_time
#print axioms EMClassification.ClassificationInput.GoodSphere.other_end_final_variation_on_any_actual_sphere_time

