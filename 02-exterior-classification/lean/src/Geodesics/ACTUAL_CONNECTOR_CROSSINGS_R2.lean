import DOC_ACTUAL_TAIL_COORDINATE_INVERSE_R4

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside} {R : ℝ}
    {hR : H.R < R} {x y : actualPathClassCover x0}

theorem tailSpatial_zero (H : ClassificationInput (M:=M) (S:=S)) (u v : SpaceModel) :
    H.tailSpatial 0 u v = mfderiv CutModel STModel H.selectedEnd.ι u v := by
  have h : H.flow.eval 0 ∘ H.selectedEnd.ι = H.selectedEnd.ι := funext fun _ => H.flow.zero _
  unfold tailSpatial
  rw [h]
  rfl

namespace ActualFirstConnector
variable (E : H.ActualFirstConnector x0 hR)

theorem initial_radial_neg (L : H.NormalLeg x0 E.start y) (hy : H.coverReach x0 y E.finish)
    (hc : IsClosed (H.closedTube R)) (hf : H.TailFloor (R • E.initial.val)) :
    H.g (H.coverPoint x0 E.start) L.k0 (H.tailSpatial 0 (R • E.initial.val) E.initial.val) < 0 := by
  obtain ⟨D⟩ := H.tailSheet_exists x0 hR E.first E.first_cont E.first_proj
  have hn := L.null_of_achronal (E.no_strict_link Relation.ReflTransGen.refl hy)
  have h0 := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hq : L.lifted 0 = D.eval (0,H.sphereLabel hR E.initial) := by
    rw [D.boundary,H.actualCoverOrbitEval_zero]
    exact L.lifted_zero
  have havoid (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : L.lifted s ∉ D.openSide := by
    obtain ⟨hl,hr⟩ := L.lifted_between s (Ioo_subset_Icc_self hs)
    refine E.outside_first D hc hl (Relation.ReflTransGen.trans hr hy) ?_
    exact fun h => hs.1.ne (L.lifted_injective h0 (Ioo_subset_Icc_self hs)
      (L.lifted_zero.trans h.symm))
  have hp : L.physical 0 = H.coverPoint x0 E.start :=
    (L.physical_eq h0).trans (congrArg (H.coverPoint x0) L.lifted_zero)
  have hpair (w : SpaceModel) :
      H.g (L.physical 0) (velocity L.physical 0) (H.tailSpatial 0 (R • E.initial.val) w) =
      H.g (H.coverPoint x0 E.start) L.k0 (H.tailSpatial 0 (R • E.initial.val) w) :=
    congrArg₂ (fun (z : M) (k : SpaceTimeModel) =>
      H.g z k (H.tailSpatial 0 (R • E.initial.val) w)) hp L.velocity_zero
  apply lt_of_eq_of_lt (hpair _).symm
  refine (D.crossing L hn E.initial 0 0 h0 hq hf havoid ?_).1 rfl
  intro w hw
  exact (hpair w).trans ((congrArg (H.g (H.coverPoint x0 E.start) L.k0)
    (H.tailSpatial_zero _ w)).trans (E.start_normal L hy w hw))

theorem final_radial_pos (L : H.NormalLeg x0 x E.finish) (hx : H.coverReach x0 E.start x)
    (hc : IsClosed (H.closedTube R)) (hf : H.TailFloor (R • E.final.val)) :
    0 < H.g (H.coverPoint x0 E.finish) L.k1 (H.tailSpatial E.time (R • E.final.val) E.final.val) := by
  obtain ⟨D⟩ := H.tailSheet_exists x0 hR E.last E.last_cont E.last_proj
  have hn := L.null_of_achronal (E.no_strict_link hx Relation.ReflTransGen.refl)
  have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hq : L.lifted 1 = D.eval (E.time,H.sphereLabel hR E.final) := by
    rw [D.boundary]
    exact L.lifted_one
  have havoid (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : L.lifted s ∉ D.openSide := by
    obtain ⟨hl,hr⟩ := L.lifted_between s (Ioo_subset_Icc_self hs)
    refine E.outside_last D hc (Relation.ReflTransGen.trans hx hl) hr ?_
    exact fun h => hs.2.ne (L.lifted_injective (Ioo_subset_Icc_self hs) h1
      (h.trans L.lifted_one.symm))
  have hp : L.physical 1 = H.coverPoint x0 E.finish :=
    (L.physical_eq h1).trans (congrArg (H.coverPoint x0) L.lifted_one)
  have hpair (w : SpaceModel) :
      H.g (L.physical 1) (velocity L.physical 1) (H.tailSpatial E.time (R • E.final.val) w) =
      H.g (H.coverPoint x0 E.finish) L.k1 (H.tailSpatial E.time (R • E.final.val) w) :=
    congrArg₂ (fun (z : M) (k : SpaceTimeModel) =>
      H.g z k (H.tailSpatial E.time (R • E.final.val) w)) hp L.velocity_one
  apply lt_of_lt_of_eq _ (hpair _)
  refine (D.crossing L hn E.final E.time 1 h1 hq hf havoid ?_).2 rfl
  exact fun w hw => (hpair w).trans (E.end_normal L hx w hw)

end ActualFirstConnector
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.tailSpatial_zero
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.initial_radial_neg
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.final_radial_pos
