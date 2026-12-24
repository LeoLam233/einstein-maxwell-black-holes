import GEODESIC_ACTUAL_LIFTED_CHAIN_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput


variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0}

namespace NormalLeg
variable (L : H.NormalLeg x0 x y)

noncomputable abbrev v0 := L.D.B.log (L.D.coord x) (L.D.coord y)
noncomputable abbrev v1 := L.D.B.tip (L.D.coord x) (L.D.coord y)
noncomputable def k0 : TVec (H.coverPoint x0 x) :=
  chartBackward L.D.center (H.coverPoint x0 x) L.v0
noncomputable def k1 : TVec (H.coverPoint x0 y) :=
  chartBackward L.D.center (H.coverPoint x0 y) L.v1
noncomputable abbrev world := L.D.B.world (L.D.coord x) (L.D.coord y)
noncomputable abbrev arc := L.D.ivp.unitArc (L.D.coord x,L.v0)

theorem src_mem : L.D.coord x ∈ Metric.ball L.D.z L.D.B.r := L.D.point L.src
theorem dst_mem : L.D.coord y ∈ Metric.ball L.D.z L.D.B.r := L.D.point L.dst

theorem arc_true : TrueGeodesicArc L.D.G L.D.O L.arc (Icc 0 1) :=
  fun _ h => L.D.ivp.unitArc_true (L.D.B.log_domain L.src_mem L.dst_mem) _
    (Icc_subset_Icc (by norm_num) le_rfl h)

theorem arc_zero : L.arc 0 = (L.D.coord x,L.v0) := L.D.ivp.unitArc_zero _
theorem arc_one : L.arc 1 = (L.D.coord y,L.v1) :=
  Prod.ext (L.D.B.geodesic_to L.src_mem L.dst_mem).2.1 rfl

theorem arc_causal (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ChartCausal L.D.G L.D.V (L.arc t).1 (L.arc t).2 :=
  L.D.B.causal_along L.D.cone L.src_mem ((L.D.B.velocity_small L.src_mem L.dst_mem).trans
    (half_lt_self L.D.B.δ_pos)) L.causal t ht

theorem k0_causal : FutureCausal H.g H.timeDirection (H.coverPoint x0 x) L.k0 :=
  (chartCausal_read H.g H.timeDirection L.D.center _ (L.D.at_source L.src) _).mp L.causal

theorem k1_causal : FutureCausal H.g H.timeDirection (H.coverPoint x0 y) L.k1 := by
  have h := L.arc_causal 1 (right_mem_Icc.mpr zero_le_one)
  rw [L.arc_one] at h
  exact (chartCausal_read H.g H.timeDirection L.D.center _ (L.D.at_source L.dst) _).mp h

theorem k0_sq : H.g (H.coverPoint x0 x) L.k0 L.k0 = L.world :=
  (chartB_read_at_source H.g L.D.center _ (L.D.at_source L.src) _ _).symm

theorem k1_sq : H.g (H.coverPoint x0 y) L.k1 L.k1 = L.world :=
  (chartB_read_at_source H.g L.D.center _ (L.D.at_source L.dst) L.v1 L.v1).symm.trans
    (L.D.B.tip_square L.D.cone.metric L.src_mem L.dst_mem)

include L in
theorem distinct : x ≠ y := by
  intro h
  subst y
  exact L.causal.nonzero (L.D.B.log_zero L.D.cone.spray L.src_mem)

theorem null_of_achronal (h : ¬ H.coverStrict x0 x y) : L.world = 0 := by
  refine le_antisymm L.causal.1 (le_of_not_gt ?_)
  exact fun hl => h (L.D.strict_log L.src L.dst ⟨hl,L.causal.2⟩)

theorem arc_null (h : L.world = 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    chartB L.D.G (L.arc t).1 (L.arc t).2 (L.arc t).2 = 0 :=
  (L.D.B.energy_at L.D.cone.metric L.src_mem ((L.D.B.velocity_small L.src_mem L.dst_mem).trans
    (half_lt_self L.D.B.δ_pos)) ht).trans h

end NormalLeg

abbrev nullChain (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) :=
  Relation.ReflTransGen (fun x y => ∃ L : H.NormalLeg x0 x y, L.world = 0)

theorem normalChain_forget (h : H.normalChain x0 x y) : H.coverReach x0 x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    obtain ⟨L⟩ := e
    exact Relation.ReflTransGen.trans ih L.link

theorem nullChain_of_achronal (h : H.normalChain x0 x y) (hn : ¬ H.coverStrict x0 x y) :
    H.nullChain x0 x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v h e ih =>
    obtain ⟨L⟩ := e
    have h₁ : ¬ H.coverStrict x0 x u := fun h' => hn ((H.actualCover_pushup x0 L.link).1 _ h')
    have h₂ : ¬ H.coverStrict x0 u v := fun h' =>
      hn ((H.actualCover_pushup x0 (normalChain_forget h)).2 _ h')
    exact Relation.ReflTransGen.tail (ih h₁) ⟨L,L.null_of_achronal h₂⟩

/-- Actual finite light-geodesic chain, with real nonzero future-null
velocities in the original spacetime at every endpoint. The remaining
corner and endpoint first variations are independent of subdivision. -/
theorem ActualFirstConnector.light_chain {R : ℝ} {hR : H.R < R}
    (E : H.ActualFirstConnector x0 hR) :
    Relation.TransGen (fun x y => ∃ L : H.NormalLeg x0 x y, L.world = 0)
      E.start E.finish := by
  have h := nullChain_of_achronal (H.normalChain_reach x0 E.link)
    (E.achronal E.initial E.final)
  have make {a b : actualPathClassCover x0} (r : actualPathClassCover x0 → actualPathClassCover x0 → Prop)
      (s : Relation.ReflTransGen r a b) (hne : a ≠ b) : Relation.TransGen r a b := by
    induction s with
    | refl => exact False.elim (hne rfl)
    | @tail i j _ e ih =>
      by_cases h' : a = i
      · exact Relation.TransGen.single (h'.symm ▸ e)
      exact Relation.TransGen.tail (ih h') e
  exact make _ h E.distinct

end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.arc_true
#print axioms EMClassification.ClassificationInput.NormalLeg.arc_causal
#print axioms EMClassification.ClassificationInput.NormalLeg.k0_causal
#print axioms EMClassification.ClassificationInput.NormalLeg.k1_causal
#print axioms EMClassification.ClassificationInput.NormalLeg.k0_sq
#print axioms EMClassification.ClassificationInput.NormalLeg.k1_sq
#print axioms EMClassification.ClassificationInput.NormalLeg.distinct
#print axioms EMClassification.ClassificationInput.NormalLeg.null_of_achronal
#print axioms EMClassification.ClassificationInput.NormalLeg.arc_null
#print axioms EMClassification.ClassificationInput.normalChain_forget
#print axioms EMClassification.ClassificationInput.nullChain_of_achronal
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.light_chain
