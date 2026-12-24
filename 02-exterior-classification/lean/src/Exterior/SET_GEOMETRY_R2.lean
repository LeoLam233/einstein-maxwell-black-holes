import INPUT_FOUNDATION

/- Existing draft block CHRONOLOGICAL_CUTOFF.r2.lean.draft -/
namespace EMClassification
open Set Function
open scoped Manifold
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

omit [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] in
theorem saturation_stable (φ : StationaryFlow M) (E : Set M)
    {x : M} (hx : x ∈ saturation φ E) (s : ℝ) :
    φ.eval s x ∈ saturation φ E := by
  obtain ⟨t,y,hy,rfl⟩ := hx
  exact ⟨s+t,y,hy,φ.add s t y⟩

theorem past_eq_of_chronological_sandwich (g : MetricField M) (V : (x : M) → TVec x)
    {A B : Set M} (hBA : B ⊆ A)
    (upper : ∀ a ∈ A, ∃ b ∈ B, Chronological g V a b) :
    chronoPast g V A = chronoPast g V B := by
  ext x
  constructor
  · rintro ⟨a,ha,hxa⟩
    obtain ⟨b,hb,hab⟩ := upper a ha
    exact ⟨b,hb,chronological_trans g V hxa hab⟩
  · rintro ⟨b,hb,hxb⟩
    exact ⟨b,hBA hb,hxb⟩

theorem future_eq_of_chronological_sandwich (g : MetricField M) (V : (x : M) → TVec x)
    {A B : Set M} (hBA : B ⊆ A)
    (lower : ∀ a ∈ A, ∃ b ∈ B, Chronological g V b a) :
    chronoFuture g V A = chronoFuture g V B := by
  ext x
  constructor
  · rintro ⟨a,ha,hax⟩
    obtain ⟨b,hb,hba⟩ := lower a ha
    exact ⟨b,hb,chronological_trans g V hba hax⟩
  · rintro ⟨b,hb,hbx⟩
    exact ⟨b,hBA hb,hbx⟩

/-- Causal-domain part of the public cutoff argument. Its remaining
    geometric premise is the timelike stationary-line sandwich,
    constructed from the far tail with the true flow derivative. -/
theorem DOC_eq_of_stationary_line_sandwich (g : MetricField M)
    (V : (x : M) → TVec x) (φ : StationaryFlow M) {E F B : Set M}
    (hE : B ⊆ saturation φ E) (hF : B ⊆ saturation φ F)
    (sandE : ∀ a ∈ saturation φ E,
      (∃ b ∈ B, Chronological g V b a) ∧ (∃ b ∈ B, Chronological g V a b))
    (sandF : ∀ a ∈ saturation φ F,
      (∃ b ∈ B, Chronological g V b a) ∧ (∃ b ∈ B, Chronological g V a b)) :
    DOC g V φ E = DOC g V φ F := by
  unfold DOC
  rw [past_eq_of_chronological_sandwich g V hE (fun a ha => (sandE a ha).2),
    past_eq_of_chronological_sandwich g V hF (fun a ha => (sandF a ha).2),
    future_eq_of_chronological_sandwich g V hE (fun a ha => (sandE a ha).1),
    future_eq_of_chronological_sandwich g V hF (fun a ha => (sandF a ha).1)]

end
end EMClassification

/- Existing draft block DOC_END_CUTOFF.lean.draft -/
namespace EMClassification
open Set

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

omit [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] in
theorem saturation_mono {flow : StationaryFlow M} {E F : Set M}
    (h : E ⊆ F) : saturation flow E ⊆ saturation flow F := by
  rintro x ⟨t,y,hy,hx⟩
  exact ⟨t,y,h hy,hx⟩

omit [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] in
theorem endTail_antitone (endMap : EuclideanSpace ℝ (Fin 3) → M) :
    Antitone (endTail endMap) := by
  intro R S h x hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨y,lt_of_le_of_lt h hy,rfl⟩

/-- The two actual radii use the *same* orbit-line set. A later proof
builds its chronological brackets from the selected timelike tail. -/
theorem DInfinity_eq_of_common_end_line (g : MetricField M)
    (V : (x : M) → TVec x) (flow : StationaryFlow M)
    (endMap : EuclideanSpace ℝ (Fin 3) → M) (R S : ℝ)
    {B : Set M}
    (common : B ⊆ saturation flow (endTail endMap (max R S)))
    (bracket : ∀ a ∈ saturation flow (endTail endMap (min R S)),
      (∃ b ∈ B, Chronological g V b a) ∧ (∃ b ∈ B, Chronological g V a b)) :
    DInfinity g V flow endMap R = DInfinity g V flow endMap S := by
  apply DOC_eq_of_stationary_line_sandwich g V flow
  · exact common.trans (saturation_mono (endTail_antitone endMap (le_max_left R S)))
  · exact common.trans (saturation_mono (endTail_antitone endMap (le_max_right R S)))
  · intro a ha
    exact bracket a (saturation_mono (endTail_antitone endMap (min_le_left R S)) ha)
  · intro a ha
    exact bracket a (saturation_mono (endTail_antitone endMap (min_le_right R S)) ha)

end EMClassification

/- Existing draft block CHRONOLOGICAL_SPHERE_TUBE.lean.draft -/
namespace EMClassification
open Set

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The large coordinate sphere can later be substituted for the entire
    original tail in both chronological operations, using a true
    common line rather than a selected new end. E and B retain their
    literal positions in the original spacetime. -/
theorem chrono_sphere_saturation_eq_tail
    (g : MetricField M) (V : (x : M) → TVec x)
    (flow : StationaryFlow M) {B E : Set M} (subset : B ⊆ E)
    {base : M} (b0 : base ∈ B)
    (brackets : ∀ x ∈ saturation flow E,
      (∃ s : ℝ, Chronological g V (flow.eval s base) x) ∧
      (∃ t : ℝ, Chronological g V x (flow.eval t base))) :
    chronoFuture g V (saturation flow B) = chronoFuture g V (saturation flow E) ∧
    chronoPast g V (saturation flow B) = chronoPast g V (saturation flow E) := by
  have hsub : saturation flow B ⊆ saturation flow E := by
    rintro z ⟨t,y,hy,h⟩
    exact ⟨t,y,subset hy,h⟩
  constructor
  · symm
    apply future_eq_of_chronological_sandwich g V hsub
    intro y hy
    obtain ⟨s,h⟩ := (brackets y hy).1
    exact ⟨flow.eval s base,⟨s,base,b0,rfl⟩,h⟩
  · symm
    apply past_eq_of_chronological_sandwich g V hsub
    intro y hy
    obtain ⟨t,h⟩ := (brackets y hy).2
    exact ⟨flow.eval t base,⟨t,base,b0,rfl⟩,h⟩

end EMClassification

/- Existing draft block HORIZON_SHEETS.lean.draft -/
namespace EMClassification
open Set Function
open scoped Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
variable [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput

variable (H : ClassificationInput (M:=M) (S:=S))

def saturatedEnd : Set M := saturation H.flow (endTail H.selectedEnd.ι H.R)

def HplusClosed : Set M := frontier (chronoPast H.g H.timeDirection H.saturatedEnd)
def HminusClosed : Set M := frontier (chronoFuture H.g H.timeDirection H.saturatedEnd)

def Hplus : Set M :=
  H.HplusClosed ∩ chronoFuture H.g H.timeDirection H.saturatedEnd

def Hminus : Set M :=
  H.HminusClosed ∩ chronoPast H.g H.timeDirection H.saturatedEnd

def cutInExterior : Set H.outside := Subtype.val ⁻¹' range H.cut.inclusion

/-- Relative closedness of the actual original section, before separating
    its component or asserting smoothness at the ambient boundary. -/
theorem cutInExterior_eq_closed_pullback :
    H.cutInExterior = Subtype.val ⁻¹' closure (range H.cut.inclusion) := by
  ext p
  change p.val ∈ range H.cut.inclusion ↔ p.val ∈ closure (range H.cut.inclusion)
  constructor
  · intro hp
    exact subset_closure hp
  · intro hp
    by_contra hn
    have he : p.val ∈ sliceEdge (range H.cut.inclusion) := ⟨hp, hn⟩
    exact Set.disjoint_left.mp H.slice_edge_exterior he p.property

theorem cutInExterior_closed : IsClosed H.cutInExterior := by
  rw [cutInExterior_eq_closed_pullback]
  exact isClosed_closure.preimage continuous_subtype_val

def cutComponent (x₀ : H.outside) : Set H.outside :=
  connectedComponentIn H.cutInExterior x₀

/-- The original distinguished component is relatively closed, as
    asserted before Proposition 3 (boundary) of the public text. -/
theorem cutComponent_closed (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior) :
    IsClosed (H.cutComponent x₀) := by
  apply isClosed_of_closure_subset
  have mem : x₀ ∈ H.cutComponent x₀ := mem_connectedComponentIn hx₀
  exact (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
    (subset_closure mem)
    (closure_minimal (connectedComponentIn_subset _ _) H.cutInExterior_closed)
end ClassificationInput
end
end EMClassification

/- Existing draft block VISIBLE_SHEET_FRONTIER.lean.draft -/
namespace EMClassification
open Set Function

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The two visible sheets of the original article are respectively
    the actual causal boundary facing the opposite open chronology,
    with no smoothness or time-character input. -/
abbrev futureVisibleSheet (g : MetricField M) (V : (x : M) → TVec x)
    (flow : StationaryFlow M) (E : Set M) : Set M :=
  frontier (chronoPast g V (saturation flow E)) ∩ chronoFuture g V (saturation flow E)

abbrev pastVisibleSheet (g : MetricField M) (V : (x : M) → TVec x)
    (flow : StationaryFlow M) (E : Set M) : Set M :=
  frontier (chronoFuture g V (saturation flow E)) ∩ chronoPast g V (saturation flow E)

/-- The future sheet lies on the exterior frontier once the two actual
    chronology sets have been proved open. It is not itself the start
    assumption and this does not identify other frontier components. -/
theorem futureVisibleSheet_subset_DOC_frontier (g : MetricField M)
    (V : (x : M) → TVec x) (flow : StationaryFlow M) (E : Set M)
    (hp : IsOpen (chronoPast g V (saturation flow E)))
    (hf : IsOpen (chronoFuture g V (saturation flow E))) :
    futureVisibleSheet g V flow E ⊆ frontier (DOC g V flow E) := by
  intro x hx
  let P := chronoPast g V (saturation flow E)
  let F := chronoFuture g V (saturation flow E)
  change x ∈ frontier P ∩ F at hx
  change x ∈ frontier (P ∩ F)
  rw [frontier, (hp.inter hf).interior_eq]
  have nc : x ∉ P := by
    have h := hx.1.2
    rwa [hp.interior_eq] at h
  refine ⟨?_, fun h => nc h.1⟩
  have hxP : x ∈ closure P := hx.1.1
  rw [mem_closure_iff_nhds]
  intro U hU
  have hF : F ∈ nhds x := hf.mem_nhds hx.2
  have hUF := Filter.inter_mem hU hF
  obtain ⟨y,hy,hP⟩ := mem_closure_iff_nhds.mp hxP (U ∩ F) hUF
  exact ⟨y,hy.1,hP,hy.2⟩

end EMClassification

/- Existing draft block DOC_PUSHUP_CONSUMER.lean.draft -/
namespace EMClassification
open Set

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The geometric push-up lemmas are local. Once established for the
same actual metric and orientation, causal convexity is a direct
consequence of the literal I⁻∩I⁺ definition; no exit assumption on
curves is used. -/
theorem DOC_mem_between_of_pushUp
    (g : MetricField M) (V : (x : M) → TVec x)
    (flow : StationaryFlow M) (E : Set M)
    (frontPush : ∀ {p x y}, Chronological g V p x → CausalReach g V x y →
      Chronological g V p y)
    (backPush : ∀ {x y q}, CausalReach g V x y → Chronological g V y q →
      Chronological g V x q)
    {x y z : M} (hx : x ∈ DOC g V flow E) (hz : z ∈ DOC g V flow E)
    (hxy : CausalReach g V x y) (hyz : CausalReach g V y z) :
    y ∈ DOC g V flow E := by
  obtain ⟨p,hp,hpx⟩ := hx.2
  obtain ⟨q,hq,hzq⟩ := hz.1
  exact ⟨⟨q,hq,backPush hyz hzq⟩,⟨p,hp,frontPush hpx hxy⟩⟩

end EMClassification

#print axioms EMClassification.DOC_eq_of_stationary_line_sandwich
#print axioms EMClassification.DInfinity_eq_of_common_end_line
#print axioms EMClassification.chrono_sphere_saturation_eq_tail
#print axioms EMClassification.ClassificationInput.cutComponent_closed
#print axioms EMClassification.futureVisibleSheet_subset_DOC_frontier
#print axioms EMClassification.DOC_mem_between_of_pushUp
