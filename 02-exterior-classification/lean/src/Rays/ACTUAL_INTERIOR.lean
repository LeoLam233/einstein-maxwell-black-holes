import RAY_ACTUAL_ATTAIN_AND_CROSS_R2
import DOC_ACTUAL_SIMPLY_CONNECTED_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)

/-- The actual connected path cover is now one-sheeted; we may transport
strict or weak causal comparisons to any prescribed lifted representatives. -/
theorem cover_injective : Injective (actualPathClassProjection x0) := by
  let _ : SimplyConnectedSpace H.outside := H.actualOutside_simplyConnected
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  change x = y at h
  subst y
  exact congrArg (fun c => (⟨x,c⟩ : actualPathClassCover x0)) (Subsingleton.elim a b)

theorem cover_strict_iff {u v : actualPathClassCover x0} :
    H.coverStrict x0 u v ↔ Chronological H.g H.timeDirection (H.coverPoint x0 u) (H.coverPoint x0 v) := by
  refine ⟨actualCoverProjectedChronological_forget _ _ _ _,?_⟩
  intro h
  obtain ⟨w,hw,he⟩ := (H.actualCover_lift_strict x0 (actualPathClassProjection x0 u)
    (actualPathClassProjection x0 v) h).1 u rfl
  have eq : w = v := H.cover_injective x0 (Subtype.ext hw)
  exact eq ▸ he

theorem cover_reach_iff {u v : actualPathClassCover x0} :
    H.coverReach x0 u v ↔ CausalIn H.g H.timeDirection H.outside
      (actualPathClassProjection x0 u) (actualPathClassProjection x0 v) := by
  refine ⟨actualCoverProjectedReach_forget _ _ _ _,?_⟩
  intro h
  obtain ⟨w,hw,he⟩ := H.actualCover_lift_reach_back x0 h v rfl
  have eq : w = u := H.cover_injective x0 hw
  exact eq ▸ he

theorem outside_past_dense (x : H.outside) (W : Set M) (hW : W ∈ 𝓝 x.val) :
    ∃ y : H.outside, y.val ∈ W ∧ Chronological H.g H.timeDirection y.val x.val := by
  obtain ⟨_,_,h⟩ := x.property.2
  obtain ⟨q,hq⟩ : ∃ q, TimelikePiece H.g H.timeDirection q x.val := by
    change Relation.TransGen (TimelikePiece H.g H.timeDirection) _ _ at h
    cases h with
    | single h' => exact ⟨_,h'⟩
    | tail _ h' => exact ⟨_,h'⟩
  obtain ⟨c,_,hc,hd,hv⟩ := hq
  have hw : W ∩ H.outside ∈ 𝓝 (c 1) := by
    rw [hc]
    exact inter_mem hW (H.actualOutside_isOpen.mem_nhds x.property)
  have hI : Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have ht : Tendsto c (𝓝[<] (1:ℝ)) (𝓝 (c 1)) :=
    (hd 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hI Ioo_subset_Icc_self)))
  obtain ⟨t,ht',ht''⟩ := ((show ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (0:ℝ) 1 from hI).and (ht.eventually hw)).exists
  refine ⟨⟨c t,ht''.2⟩,ht''.1,?_⟩
  have hh := timelikePiece_positiveAffineCut H.g H.timeDirection c ht'.1.le ht'.2 le_rfl hd hv
  rw [hc] at hh
  exact Relation.TransGen.single hh

theorem cover_reach_closure {u v : actualPathClassCover x0} {K : Set H.outside}
    (h : H.coverReach x0 u v) (hv : actualPathClassProjection x0 v ∈ K) :
    H.coverPoint x0 u ∈ closure (H.upperPast K) := by
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨y,hy,hs⟩ := H.outside_past_dense (actualPathClassProjection x0 u) W hW
  obtain ⟨w,hw,he⟩ := (H.actualCover_lift_strict x0 y (actualPathClassProjection x0 u) hs).2 u rfl
  have hc := (H.cover_strict_iff x0).mp ((H.actualCover_pushup x0 h).1 _ he)
  exact ⟨y.val,hy,_,⟨_,hv,rfl⟩,hw ▸ hc⟩

end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

theorem no_tube (hc : IsClosed (H.closedTube R))
    (h₁ : H.coverReach x0 E.start x) (h₂ : H.coverReach x0 x E.finish) (hne : x ≠ E.finish) :
    actualPathClassProjection x0 x ∉ H.closedTube R := by
  obtain ⟨D⟩ := H.tailSheet_exists x0 hR E.last E.last_cont E.last_proj
  rintro ⟨a,ha,he⟩
  have hx : x ∈ D.closedSide := ⟨a,ha,
    H.cover_injective x0 ((congrFun D.proj a).trans he)⟩
  obtain ⟨t,u,hu⟩ := D.rim x hx (E.outside_last D hc h₁ h₂ hne)
  subst x
  exact hne (E.last_tube t u h₁ h₂).2

theorem in_frontier (h₁ : H.coverReach x0 E.start x) (h₂ : H.coverReach x0 x E.finish) :
    H.coverPoint x0 x ∈ frontier (H.spherePast hR E.time) := by
  have hv : actualPathClassProjection x0 E.finish ∈ range (H.sphereAt hR E.time) :=
    ⟨E.final,E.finish_proj.symm⟩
  refine ⟨H.cover_reach_closure x0 h₂ hv,?_⟩
  intro h
  obtain ⟨_,⟨_,⟨b,rfl⟩,rfl⟩,hs⟩ := interior_subset h
  have he : actualPathClassProjection x0 (H.actualCoverOrbitEval x0 E.time (E.last b)) =
      H.sphereAt hR E.time b := by
    rw [H.actualCoverOrbitEval_projection]
    exact congrArg (fun z => H.actualCoverOrbitClock z E.time) (congrFun E.last_proj b)
  have hp : H.coverStrict x0 x (H.actualCoverOrbitEval x0 E.time (E.last b)) := by
    apply (H.cover_strict_iff x0).mpr
    unfold coverPoint
    rw [he]
    exact hs
  exact E.achronal b ((H.actualCover_pushup x0 h₁).2 _ hp)

/-- A shorter positive segment of an actual past ray still ends on N_t.
The terminal sphere itself is excluded. -/
theorem shorter (hc : IsClosed (H.closedTube R))
    (h₁ : H.coverReach x0 E.start x) (h₂ : H.coverReach x0 x E.finish) (hne : x ≠ E.finish) :
    H.coverPoint x0 x ∈ H.raySheet hR E.time := by
  refine ⟨⟨(actualPathClassProjection x0 x).property.2,?_⟩,E.in_frontier h₁ h₂⟩
  rintro ⟨u,hu,he⟩
  have hux : u = actualPathClassProjection x0 x := Subtype.ext he
  exact E.no_tube hc h₁ h₂ hne (hux ▸ hu)

theorem matching_other_sphere (L : H.NormalLeg x0 x y) (K : H.NormalLeg x0 y z)
    (hx : H.coverReach x0 E.start x) (v : ActualEndUnitSphere)
    (hz : H.coverReach x0 z (H.actualCoverOrbitEval x0 E.time (E.last v))) :
    ∃ r : ℝ, 0 < r ∧ K.k0 = r • L.k1 := by
  have hn : ¬ H.coverStrict x0 x z := fun h => E.achronal v
    ((H.actualCover_pushup x0 hx).2 _ ((H.actualCover_pushup x0 hz).1 _ h))
  exact L.no_corner K (L.null_of_achronal fun h => hn ((H.actualCover_pushup x0 K.link).1 _ h))
    (K.null_of_achronal fun h => hn ((H.actualCover_pushup x0 L.link).2 _ h)) hn

end ActualSphereRay
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.cover_injective
#print axioms EMClassification.ClassificationInput.cover_strict_iff
#print axioms EMClassification.ClassificationInput.cover_reach_iff
#print axioms EMClassification.ClassificationInput.outside_past_dense
#print axioms EMClassification.ClassificationInput.cover_reach_closure
#print axioms EMClassification.ClassificationInput.ActualSphereRay.no_tube
#print axioms EMClassification.ClassificationInput.ActualSphereRay.in_frontier
#print axioms EMClassification.ClassificationInput.ActualSphereRay.shorter
#print axioms EMClassification.ClassificationInput.ActualSphereRay.matching_other_sphere
