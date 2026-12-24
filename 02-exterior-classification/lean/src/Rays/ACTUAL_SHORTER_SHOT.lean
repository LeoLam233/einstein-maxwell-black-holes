import RAY_ACTUAL_SHOT_ORDERED_PREFIX

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {x : actualPathClassCover x₀} {R : ℝ} {hR : H.R < R}
  {E : H.ActualSphereRay x₀ hR} {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

/-- Cutting a genuine normalized ray at a shorter past parameter
preserves the elapsed time, not just its label and sphere normal. -/
theorem Shot.shorter_shot (h : E.Shot x s k f) (hs : H.GoodSphere R)
    (hx : H.coverReach x₀ E.start x) {t : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    ∃ Q : H.ActualSphereRay x₀ hR, Q.final = E.final ∧ Q.time = E.time ∧
      ∃ l g, Q.Shot Q.start t l g := by
  have htI : s-t ∈ Icc (0:ℝ) s := ⟨sub_nonneg.mpr hts,sub_le_self _ ht.le⟩
  obtain ⟨y,w,hpre,hsuf,hxy,hyE,_,hy⟩ := h.split_lifted htI
  rw [sub_sub_cancel] at hsuf
  let Q := E.rebase hs.closed (hx.trans hxy) hyE (hy (sub_lt_self _ ht))
  obtain ⟨u,l,g,hg⟩ := Q.can_shoot hs
  have hgfl := hg.flight
  change H.Flight u (H.coverPoint x₀ y,l) (H.coverPoint x₀ E.finish,E.endTangent) at hgfl
  have hu : u = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have huI : s-u ∈ Icc (0:ℝ) s :=
        ⟨sub_nonneg.mpr (hlt.le.trans hts),sub_le_self _ hg.pos.le⟩
      obtain ⟨z,v,h₁,h₂,_,_,_,_⟩ := h.split_lifted huI
      rw [sub_sub_cancel] at h₂
      have hyz : y = z := H.cover_injective x₀ (Subtype.ext (congrArg Prod.fst (hgfl.left h₂)))
      exact h.ordered_prefix_distinct htI huI (sub_lt_sub_left hlt s) hpre h₁ hyz
    · obtain ⟨z,v,_,h₂,_,_,hz,_⟩ := hg.split_lifted
        ⟨sub_nonneg.mpr hgt.le,sub_le_self _ ht.le⟩
      rw [sub_sub_cancel] at h₂
      change H.Flight t (H.coverPoint x₀ z,v) (H.coverPoint x₀ E.finish,E.endTangent) at h₂
      have hzy : z = y := H.cover_injective x₀ (Subtype.ext (congrArg Prod.fst (h₂.left hsuf)))
      exact hz (sub_pos.mpr hgt) hzy
  exact ⟨Q,rfl,rfl,l,g,hu ▸ hg⟩

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.shorter_shot
