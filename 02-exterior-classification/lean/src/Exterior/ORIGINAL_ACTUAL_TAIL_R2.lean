import DOC_SWEEP_COMPACT_DOMINANCE_R3
import DOC_FAR_POLYGON_GEOMETRY_R2
import DOC_STATIONARY_TRUE_SWEEP_R2
import DOC_CAUSAL_RESTRICTION_R2
import DOC_SET_GEOMETRY_R2
import Mathlib.Topology.Connected.PathConnected

open Set

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFarLeg_chronological
    (H : ClassificationInput (M:=M) (S:=S)) (x y : SpaceModel)
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, H.R < ‖farAffineSegment x y t‖) :
    ∃ C : ℝ, Chronological H.g H.timeDirection (H.selectedEnd.ι x)
      (H.flow.eval C (H.selectedEnd.ι y)) := by
  let J : Set ℝ := {t | H.R < ‖farAffineSegment x y t‖}
  let c : ℝ → M := fun t => H.selectedEnd.ι (farAffineSegment x y t)
  have hJ : IsOpen J := isOpen_lt continuous_const (actualFarAffineSegment_contMDiff x y).continuous.norm
  have hK : Icc (0 : ℝ) 1 ⊆ J := fun _ ht => inside _ ht
  have hcTop : ContMDiffOn RModel STModel ((⊤ : ENat) : WithTop ENat) c J :=
    H.selectedEnd.smooth.comp (actualFarAffineSegment_contMDiff x y).contMDiffOn
      (fun _ ht => H.beyond_original_radius.trans ht)
  have hc : ContMDiffOn RModel STModel 1 c J := hcTop.of_le (by simp)
  have hFar : MapsTo c (Icc (0 : ℝ) 1) (endTail H.selectedEnd.ι H.R) :=
    fun t ht => ⟨farAffineSegment x y t, inside t ht, rfl⟩
  obtain ⟨C, _, hC⟩ := H.actualCompactSweepDominance c hJ hc hK hFar
  have hdc : ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt RModel STModel c t := by
    intro t ht
    exact (hc.contMDiffAt (hJ.mem_nhds (hK ⟨ht.1.le,ht.2.le⟩))).mdifferentiableAt (by simp)
  have hs := H.actual_sweep_timelikePiece c C (hc.continuousOn.mono hK) hdc
    (fun t ht => hC t ⟨ht.1.le,ht.2.le⟩)
  exact ⟨C, Relation.TransGen.single (by simpa [c, farAffineSegment] using hs)⟩

/-- The actual cut geometry supplies four globally valid closed legs, which
are swept separately and combined using the original stationary group law. -/
theorem ClassificationInput.actualFarCut_chronological_sweep
    (H : ClassificationInput (M:=M) (S:=S)) (x y : SpaceModel)
    (hx : H.R < ‖x‖) (hy : H.R < ‖y‖) :
    ∃ C : ℝ, Chronological H.g H.timeDirection (H.selectedEnd.ι x)
      (H.flow.eval C (H.selectedEnd.ι y)) := by
  obtain ⟨X,Z,Y,h⟩ := H.actual_far_polygon_on_cut x y hx hy
  obtain ⟨a, ha⟩ := H.actualFarLeg_chronological x X (fun t ht => (h t ht).1)
  obtain ⟨b, hb⟩ := H.actualFarLeg_chronological X Z (fun t ht => (h t ht).2.1)
  obtain ⟨c, hc⟩ := H.actualFarLeg_chronological Z Y (fun t ht => (h t ht).2.2.1)
  obtain ⟨d, hd⟩ := H.actualFarLeg_chronological Y y (fun t ht => (h t ht).2.2.2)
  exact ⟨a + b + c + d, H.concat_stationary_legs (a+b+c) d
    (H.concat_stationary_legs (a+b) c (H.concat_stationary_legs a b ha hb) hc) hd⟩

/-- Every event in the original stationary saturated tail is strictly
between two events on the same actual chosen far orbit. -/
theorem ClassificationInput.actualOriginalTail_sandwich
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖)
    (p : M) (hp : p ∈ saturation H.flow (endTail H.selectedEnd.ι H.R)) :
    (∃ a : ℝ, Chronological H.g H.timeDirection (H.flow.eval a (H.selectedEnd.ι x)) p) ∧
    (∃ b : ℝ, Chronological H.g H.timeDirection p (H.flow.eval b (H.selectedEnd.ι x))) := by
  obtain ⟨t, q, hq, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  obtain ⟨C, hC⟩ := H.actualFarCut_chronological_sweep x y hx hy
  obtain ⟨D, hD⟩ := H.actualFarCut_chronological_sweep y x hy hx
  have hlo := H.stationary_chronological (t-C) hC
  rw [← H.flow.add, sub_add_cancel] at hlo
  have hhi := H.stationary_chronological t hD
  rw [← H.flow.add] at hhi
  exact ⟨⟨t-C,hlo⟩, ⟨t+D,hhi⟩⟩

/-- Both original chronology sets are read from the same selected stationary
line, not merely an equality of the intersections. -/
theorem ClassificationInput.chronoOriginalTail_eq_sameLine
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖) :
    let E := saturation H.flow (endTail H.selectedEnd.ι H.R)
    let L := range (fun t : ℝ => H.flow.eval t (H.selectedEnd.ι x))
    chronoPast H.g H.timeDirection E = chronoPast H.g H.timeDirection L ∧
      chronoFuture H.g H.timeDirection E = chronoFuture H.g H.timeDirection L := by
  let E := saturation H.flow (endTail H.selectedEnd.ι H.R)
  let L := range (fun t : ℝ => H.flow.eval t (H.selectedEnd.ι x))
  have hsub : L ⊆ E := by
    rintro p ⟨t,rfl⟩
    exact ⟨t, H.selectedEnd.ι x, ⟨x,hx,rfl⟩, rfl⟩
  constructor
  · ext p
    constructor
    · rintro ⟨q,hq,hpq⟩
      obtain ⟨t, hqt⟩ := (H.actualOriginalTail_sandwich x hx q hq).2
      exact ⟨_, ⟨t,rfl⟩, hpq.trans hqt⟩
    · rintro ⟨q,hq,hpq⟩
      exact ⟨q, hsub hq, hpq⟩
  · ext p
    constructor
    · rintro ⟨q,hq,hqp⟩
      obtain ⟨t, htq⟩ := (H.actualOriginalTail_sandwich x hx q hq).1
      exact ⟨_, ⟨t,rfl⟩, htq.trans hqp⟩
    · rintro ⟨q,hq,hqp⟩
      exact ⟨q, hsub hq, hqp⟩

end EMClassification

open Set unitInterval

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The path is the existing closed parameter causal witness, now read in the
original exterior subtype. No smoothing, extension, or new causal piece. -/
theorem causalPieceIn_joined {D : Set M} {g : MetricField M}
    {V : (x : M) → TVec x} {x y : D} (h : CausalPieceIn g V D x y) : Joined x y := by
  obtain ⟨c, hc0, hc1, hcD, hc, _⟩ := h
  let f : I → D := fun t => ⟨c t.val, hcD t.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp hc
  exact ⟨⟨⟨f,hf⟩, Subtype.ext hc0, Subtype.ext hc1⟩⟩

theorem causalIn_joined {D : Set M} {g : MetricField M}
    {V : (x : M) → TVec x} {x y : D} (h : CausalIn g V D x y) : Joined x y := by
  unfold CausalIn at h
  induction h with
  | refl => exact Joined.refl _
  | tail _ hy ih => exact ih.trans (causalPieceIn_joined hy)

/-- A common original stationary line in the exterior, and a causal chain
from some point of that line to each point, connect the original subtype. -/
theorem docPathConnected_of_stationaryLine {D : Set M} {g : MetricField M}
    {V : (x : M) → TVec x} (L : ℝ → D) (hL : Continuous L)
    (hreach : ∀ x : D, ∃ t : ℝ, CausalIn g V D (L t) x) : PathConnectedSpace D := by
  refine ⟨⟨L 0⟩, ?_⟩
  intro x y
  obtain ⟨t, ht⟩ := hreach x
  obtain ⟨s, hs⟩ := hreach y
  have hline : Joined (L t) (L s) := (PathConnectedSpace.joined t s).map hL
  exact (causalIn_joined ht).symm.trans (hline.trans (causalIn_joined hs))

omit [ChartedSpace SpaceTimeModel M] in
theorem actualOrbitPathConnected (φ : StationaryFlow M) (D : Set M)
    [PathConnectedSpace D] : PathConnectedSpace (OrbitSpace φ D) := by
  let π : D → OrbitSpace φ D := Quotient.mk (orbitSetoid φ D)
  have hs : Function.Surjective π := by
    intro y
    refine Quotient.inductionOn y ?_
    intro x
    exact ⟨x, rfl⟩
  have hc : Continuous π := continuous_coinduced_rng
  exact hs.pathConnectedSpace hc

/-- Take `A` to be the actual saturation of the original end cut.  The
chronological chain links points of that very same exterior. -/
theorem actualChronoPastFuturePathConnected {g : MetricField M}
    {V : (x : M) → TVec x} (A : Set M)
    (L : ℝ → ↑(chronoPast g V A ∩ chronoFuture g V A)) (hL : Continuous L)
    (hreach : ∀ x : ↑(chronoPast g V A ∩ chronoFuture g V A),
      ∃ t : ℝ, Chronological g V (L t).val x.val) :
    PathConnectedSpace ↑(chronoPast g V A ∩ chronoFuture g V A) := by
  apply docPathConnected_of_stationaryLine L hL
  intro x
  obtain ⟨t, ht⟩ := hreach x
  exact ⟨t, chronological_to_relative_actual g V A ht (L t).property x.property⟩

end EMClassification

open Set

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Same original exterior, same stationary line. The lower chronological
sandwich is the only geometric input not already paid by these imports. -/
theorem ClassificationInput.outside_pathConnected_of_lineReach
    (H : ClassificationInput (M:=M) (S:=S)) (x : M)
    (hx : x ∈ endTail H.selectedEnd.ι H.R)
    (hT : ∀ t, FutureTimelike H.g H.timeDirection (H.flow.eval t x) (H.T (H.flow.eval t x)))
    (hreach : ∀ y : H.outside, ∃ t : ℝ,
      Chronological H.g H.timeDirection (H.flow.eval t x) y.val) :
    PathConnectedSpace H.outside := by
  let L := H.actualDOCLine x hx hT
  have hL : Continuous L := by
    apply Continuous.subtype_mk
    exact H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  exact actualChronoPastFuturePathConnected
    (saturation H.flow (endTail H.selectedEnd.ι H.R)) L hL hreach

/-- It suffices to reach the original saturated tail from the one actual
stationary line. The rest of each chain is already in the definition of DOC. -/
theorem ClassificationInput.outside_pathConnected_of_tailReach
    (H : ClassificationInput (M:=M) (S:=S)) (x : M)
    (hx : x ∈ endTail H.selectedEnd.ι H.R)
    (hT : ∀ t, FutureTimelike H.g H.timeDirection (H.flow.eval t x) (H.T (H.flow.eval t x)))
    (hreach : ∀ y ∈ saturation H.flow (endTail H.selectedEnd.ι H.R), ∃ t : ℝ,
      Chronological H.g H.timeDirection (H.flow.eval t x) y) :
    PathConnectedSpace H.outside := by
  apply H.outside_pathConnected_of_lineReach x hx hT
  intro y
  have hy := y.property
  change y.val ∈ chronoPast H.g H.timeDirection (saturation H.flow (endTail H.selectedEnd.ι H.R)) ∩
    chronoFuture H.g H.timeDirection (saturation H.flow (endTail H.selectedEnd.ι H.R)) at hy
  obtain ⟨u, hu, huy⟩ := hy.2
  obtain ⟨t, ht⟩ := hreach u hu
  exact ⟨t, ht.trans huy⟩

end EMClassification

open Set

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Any farther representative of the original sufficiently distant tail
gives the same original standard D∞. The shared line belongs to the farther
tail itself. -/
theorem ClassificationInput.outside_eq_farther_cutoff
    (H : ClassificationInput (M:=M) (S:=S)) (r : ℝ) (hr : H.R ≤ r) :
    H.outside = DInfinity H.g H.timeDirection H.flow H.selectedEnd.ι r := by
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel r
  let L := range (fun t : ℝ => H.flow.eval t (H.selectedEnd.ι x))
  apply DInfinity_eq_of_common_end_line H.g H.timeDirection H.flow H.selectedEnd.ι H.R r (B := L)
  · rw [max_eq_right hr]
    rintro _ ⟨t,rfl⟩
    exact ⟨t, H.selectedEnd.ι x, ⟨x,hx,rfl⟩,rfl⟩
  · rw [min_eq_left hr]
    intro p hp
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := H.actualOriginalTail_sandwich x (hr.trans_lt hx) p hp
    exact ⟨⟨_,⟨a,rfl⟩,ha⟩,⟨_,⟨b,rfl⟩,hb⟩⟩

/-- Connectedness comes from the true original tail brackets and the actual
physical line, not from a new connectedness assumption on D∞. -/
theorem ClassificationInput.outside_actualPathConnected
    (H : ClassificationInput (M:=M) (S:=S)) : PathConnectedSpace H.outside := by
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  have hx' : H.selectedEnd.ι x ∈ endTail H.selectedEnd.ι H.R := ⟨x,hx,rfl⟩
  exact H.outside_pathConnected_of_tailReach (H.selectedEnd.ι x) hx'
    (H.futureGeneratorOnOriginalTailOrbit hx') (fun p hp => (H.actualOriginalTail_sandwich x hx p hp).1)

end EMClassification

#print axioms EMClassification.ClassificationInput.actualFarLeg_chronological
#print axioms EMClassification.ClassificationInput.actualFarCut_chronological_sweep
#print axioms EMClassification.ClassificationInput.actualOriginalTail_sandwich
#print axioms EMClassification.ClassificationInput.chronoOriginalTail_eq_sameLine
#print axioms EMClassification.causalPieceIn_joined
#print axioms EMClassification.causalIn_joined
#print axioms EMClassification.actualChronoPastFuturePathConnected
#print axioms EMClassification.ClassificationInput.outside_pathConnected_of_tailReach
#print axioms EMClassification.ClassificationInput.outside_eq_farther_cutoff
#print axioms EMClassification.ClassificationInput.outside_actualPathConnected
