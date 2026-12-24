import INPUT_FOUNDATION
import Mathlib.Topology.Connected.Basic

/-! Independent test of the input construction. It starts before a
ClassificationInput exists. Neither compact_part nor cover_closure nor
pairwise disjointness at an initial chart radius is supplied. -/
namespace EMClassification.ReleaseTests
open Set Function Topology
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false

universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]

theorem falloff_restrict {a b α : ℝ} {k : ℕ} {f : SpaceModel → ℝ}
    (h : DerivativeFalloff a α k f) (ab : a ≤ b) : DerivativeFalloff b α k f := by
  obtain ⟨C,hC,hf⟩ := h
  exact ⟨C,hC,fun x hx => hf x (ab.trans_lt hx)⟩

/-- Moving the chart boundary preserves the immersion, chart inverse, physical
normal, induced metric, second fundamental form and derivative estimates. -/
def raisedEnd {g : MetricField M} {V : (p : M) → TVec p} {j : S → M}
    (e : OriginalAsymptoticEnd g V j) (b : ℝ) (hb : e.R₀ < b) :
    OriginalAsymptoticEnd g V j where
  ι := e.ι
  R₀ := b
  R₀_pos := e.R₀_pos.trans hb
  embedded := by
    have h : {x : SpaceModel | b < ‖x‖} ⊆ {x : SpaceModel | e.R₀ < ‖x‖} :=
      fun _ hx => hb.trans hx
    exact e.embedded.comp (IsEmbedding.inclusion h)
  smooth := e.smooth.mono fun _ hx => hb.trans hx
  site := e.site ∩ e.cutChartInverse ⁻¹' {x : SpaceModel | b < ‖x‖}
  site_open := e.chartInverseSmooth.continuousOn.isOpen_inter_preimage e.site_open
    (isOpen_lt continuous_const continuous_norm)
  cutChart := e.cutChart
  cutChartInverse := e.cutChartInverse
  chartTo := by
    intro x hx
    refine ⟨e.chartTo (hb.trans hx), ?_⟩
    change b < ‖e.cutChartInverse (e.cutChart x)‖
    rw [e.chartLeft (hb.trans hx)]
    exact hx
  chartInv := fun _ hx => hx.2
  chartLeft := e.chartLeft.mono fun _ hx => hb.trans hx
  chartRight := e.chartRight.mono fun _ hx => hx.1
  chartSmooth := e.chartSmooth.mono fun _ hx => hb.trans hx
  chartInverseSmooth := e.chartInverseSmooth.mono fun _ hx => hx.1
  sameCut := e.sameCut.mono fun _ hx => hb.trans hx
  normal := e.normal
  normal_actual := fun x hx => e.normal_actual x (hb.trans hx)
  exponent := e.exponent
  af := ⟨e.af.1,fun i j => falloff_restrict (e.af.2.1 i j) hb.le,
    fun i j => falloff_restrict (e.af.2.2 i j) hb.le⟩

/-- Two different topological ends have disjoint chosen components for some compact set. -/
theorem separated_components {X : Type*} [TopologicalSpace X] {e f : TopologicalEnd X}
    (ne : e ≠ f) : ∃ K, Disjoint (e.side K) (f.side K) := by
  by_contra no
  have h : e.side = f.side := by
    funext K
    have hit : ¬ Disjoint (e.side K) (f.side K) := fun h => no ⟨K,h⟩
    obtain ⟨p,hp,hp'⟩ := Set.not_disjoint_iff.mp hit
    obtain ⟨x,_,hx⟩ := e.component K
    obtain ⟨y,_,hy⟩ := f.component K
    rw [hx] at hp
    rw [hy] at hp'
    rw [hx,hy,connectedComponentIn_eq hp,connectedComponentIn_eq hp']
  apply ne
  cases e
  cases f
  cases h
  rfl

/-- One compact set suffices for a finite collection of distinct ends. -/
theorem simultaneous_separation {X I : Type*} [TopologicalSpace X] [Finite I]
    (e : I → TopologicalEnd X) (inj : Injective e) :
    ∃ K, Pairwise fun i j => Disjoint ((e i).side K) ((e j).side K) := by
  classical
  have each (i j : I) : ∃ K, i ≠ j → Disjoint ((e i).side K) ((e j).side K) := by
    by_cases h : i = j
    · exact ⟨⟨∅,isCompact_empty⟩,fun ne => False.elim (ne h)⟩
    obtain ⟨K,d⟩ := separated_components (inj.ne h)
    exact ⟨K,fun _ => d⟩
  choose K sep using each
  let L : {s : Set X // IsCompact s} :=
    ⟨⋃ i, ⋃ j, (K i j).val, isCompact_iUnion fun i => isCompact_iUnion fun j => (K i j).property⟩
  refine ⟨L,?_⟩
  intro i j ne
  have inc : (K i j).val ⊆ L.val :=
    fun _ h => mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,h⟩⟩
  exact (sep i j ne).mono ((e i).compatible _ L inc) ((e j).compatible _ L inc)

/-- All geometric fields apart from the packaging of the finite AF end cover
are the original ones. Only the literal compact remainder is provided here. -/
structure GeometricData [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] where
  hausdorff : T2Space M
  secondCountable : SecondCountableTopology M
  g : MetricField M
  F : MetricField M
  g_smooth : SmoothTwoTensor g
  F_smooth : SmoothTwoTensor F
  lorentz : LorentzSignature g
  F_alt : IsAlternating F
  timeDirection : (x : M) → TVec x
  direction_continuous : ContinuousDirection timeDirection
  timelike_direction : ∀ x, g x (timeDirection x) (timeDirection x) < 0
  T : (x : M) → TVec x
  flow : StationaryFlow M
  flow_smooth : ContMDiff (RModel.prod STModel) STModel ∞
    (fun (p : ℝ × M) => flow.eval p.1 p.2)
  complete_generator : Generates flow T
  metric_stationary : StationaryTensor flow g
  field_stationary : StationaryTensor flow F
  equations : PhysicalEquations g F
  cut : OriginalCut (S := S) g timeDirection
  selectedEnd : OriginalAsymptoticEnd g timeDirection cut.inclusion
  R : ℝ
  beyond_original_radius : selectedEnd.R₀ < R
  future_tail : ∀ x : SpaceModel, R < ‖x‖ → FutureTimelike g timeDirection (selectedEnd.ι x) (T (selectedEnd.ι x))
  closure_with_boundary : Nonempty (ChartedSpace (EuclideanHalfSpace 3)
    {p : M // p ∈ closure (range cut.inclusion)})
  endCount : ℕ
  finiteEnds : Fin endCount → OriginalAsymptoticEnd g timeDirection cut.inclusion
  radius : Fin endCount → ℝ
  late : ∀ i, (finiteEnds i).R₀ < radius i
  compact : IsCompact (closure (range cut.inclusion) \
    ⋃ i, (finiteEnds i).ι '' {x : SpaceModel | radius i < ‖x‖})
  globally_hyperbolic : GlobalHyperbolicityOn g timeDirection
    (DInfinity g timeDirection flow selectedEnd.ι R)
  horizon_nonempty : (frontier (DInfinity g timeDirection flow selectedEnd.ι R)).Nonempty
  slice_edge_exterior : Disjoint (sliceEdge (range cut.inclusion))
    (DInfinity g timeDirection flow selectedEnd.ι R)

namespace GeometricData
variable [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  (D : GeometricData (M:=M) (S:=S))
abbrev X := {p : M // p ∈ closure (range D.cut.inclusion)}

def distinctEnds : Prop :=
  ∃ e : Fin D.endCount → TopologicalEnd D.X, Injective e ∧
    ∀ i K, ∃ a : ℝ, (D.finiteEnds i).R₀ < a ∧
      (Subtype.val : D.X → M) ⁻¹' endTail (D.finiteEnds i).ι a ⊆ (e i).side K

theorem onCut (i : Fin D.endCount) (x : SpaceModel) (hx : (D.finiteEnds i).R₀ < ‖x‖) :
    (D.finiteEnds i).ι x ∈ closure (range D.cut.inclusion) :=
  subset_closure ⟨(D.finiteEnds i).cutChart x,((D.finiteEnds i).sameCut hx).symm⟩

def chosenRadii (b : Fin D.endCount → ℝ) : Prop :=
  (∀ i, D.radius i ≤ b i) ∧
    Pairwise fun i j => Disjoint (endTail (D.finiteEnds i).ι (b i))
      (endTail (D.finiteEnds j).ι (b j))

theorem can_choose (h : D.distinctEnds) : ∃ b, D.chosenRadii b := by
  obtain ⟨e,inj,rep⟩ := h
  obtain ⟨K,d⟩ := simultaneous_separation e inj
  choose a ha hit using fun i => rep i K
  refine ⟨fun i => max (D.radius i) (a i), fun _ => le_max_left _ _,?_⟩
  intro i j ne
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hx' := (le_max_right (D.radius i) (a i)).trans_lt hx
  have hy' := (le_max_right (D.radius j) (a j)).trans_lt hy
  let z : D.X := ⟨_, D.onCut i x ((ha i).trans hx')⟩
  exact disjoint_left.mp (d ne) (hit i (show z ∈ _ from ⟨x,hx',rfl⟩))
    (hit j (show z ∈ _ from ⟨y,hy',he⟩))

def filling (b : Fin D.endCount → ℝ) : Set M :=
  (closure (range D.cut.inclusion) \ ⋃ i, endTail (D.finiteEnds i).ι (D.radius i)) ∪
  ⋃ i, (D.finiteEnds i).ι '' {x : SpaceModel | D.radius i ≤ ‖x‖ ∧ ‖x‖ ≤ b i}

theorem filling_compact (b : Fin D.endCount → ℝ) : IsCompact (D.filling b) := by
  refine D.compact.union (isCompact_iUnion fun i => ?_)
  have co : IsCompact {x : SpaceModel | D.radius i ≤ ‖x‖ ∧ ‖x‖ ≤ b i} := by
    apply (isCompact_closedBall (0 : SpaceModel) (b i)).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro x hx
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hx.2
  exact co.image_of_continuousOn ((D.finiteEnds i).smooth.continuousOn.mono
    fun _ hx => (D.late i).trans_le hx.1)

theorem split_cover (b : Fin D.endCount → ℝ) (hb : ∀ i, D.radius i ≤ b i)
    (T : Fin D.endCount → Set M)
    (lo : ∀ i, endTail (D.finiteEnds i).ι (b i) ⊆ T i)
    (hi : ∀ i, T i ⊆ (D.finiteEnds i).ι '' {x : SpaceModel | b i ≤ ‖x‖}) :
    closure (range D.cut.inclusion) = D.filling b ∪ ⋃ i, T i := by
  ext p
  constructor
  · intro hp
    by_cases h : p ∈ ⋃ i, endTail (D.finiteEnds i).ι (D.radius i)
    · obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp h
      by_cases under : ‖x‖ ≤ b i
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,x,⟨le_of_lt hx,under⟩,rfl⟩))
      exact Or.inr (mem_iUnion.mpr ⟨i,lo i ⟨x,lt_of_not_ge under,rfl⟩⟩)
    exact Or.inl (Or.inl ⟨hp,h⟩)
  · rintro ((hp|hp)|hp)
    · exact hp.1
    · obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hp
      exact D.onCut i x ((D.late i).trans_le hx.1)
    · obtain ⟨i,hi'⟩ := mem_iUnion.mp hp
      obtain ⟨x,hx,rfl⟩ := hi i hi'
      exact D.onCut i x (((D.late i).trans_le (hb i)).trans_le hx)

def intoInput (b : Fin D.endCount → ℝ) (hb : D.chosenRadii b) :
    ClassificationInput (M:=M) (S:=S) where
  hausdorff := D.hausdorff
  secondCountable := D.secondCountable
  g := D.g
  F := D.F
  g_smooth := D.g_smooth
  F_smooth := D.F_smooth
  lorentz := D.lorentz
  F_alt := D.F_alt
  timeDirection := D.timeDirection
  direction_continuous := D.direction_continuous
  timelike_direction := D.timelike_direction
  T := D.T
  flow := D.flow
  flow_smooth := D.flow_smooth
  complete_generator := D.complete_generator
  metric_stationary := D.metric_stationary
  field_stationary := D.field_stationary
  equations := D.equations
  cut := D.cut
  selectedEnd := D.selectedEnd
  R := D.R
  beyond_original_radius := D.beyond_original_radius
  future_tail := D.future_tail
  closure_with_boundary := D.closure_with_boundary
  compact_part := D.filling b
  compact_part_compact := D.filling_compact b
  endCount := D.endCount
  finiteEnds := fun i => raisedEnd (D.finiteEnds i) (b i) ((D.late i).trans_le (hb.1 i))
  cover_closure := D.split_cover b hb.1 (fun i => endTail (D.finiteEnds i).ι (b i))
    (fun _ => Subset.rfl)
    (by rintro i _ ⟨x,hx,rfl⟩; exact ⟨x,(show b i < ‖x‖ from hx).le,rfl⟩)
  end_tails_disjoint := hb.2
  globally_hyperbolic := D.globally_hyperbolic
  horizon_nonempty := D.horizon_nonempty
  slice_edge_exterior := D.slice_edge_exterior

theorem closed_cover (b : Fin D.endCount → ℝ) (hb : D.chosenRadii b) :
    let H := D.intoInput b hb
    ∃ (a : Fin H.endCount → ℝ) (K : Set M),
      (∀ i, (H.finiteEnds i).R₀ < a i) ∧ IsCompact K ∧
      closure (range H.cut.inclusion) = K ∪ ⋃ i, (H.finiteEnds i).ι '' {x : SpaceModel | a i ≤ ‖x‖} := by
  let a i := b i + 1
  refine ⟨a,D.filling a,fun i => lt_add_one _,D.filling_compact a,?_⟩
  exact D.split_cover a (fun i => (hb.1 i).trans (lt_add_one _).le)
    (fun i => (D.finiteEnds i).ι '' {x : SpaceModel | a i ≤ ‖x‖})
    (by rintro i _ ⟨x,hx,rfl⟩; exact ⟨x,(show a i < ‖x‖ from hx).le,rfl⟩)
    (fun _ => Subset.rfl)

#print axioms can_choose
#print axioms closed_cover
end GeometricData
end
end EMClassification.ReleaseTests
