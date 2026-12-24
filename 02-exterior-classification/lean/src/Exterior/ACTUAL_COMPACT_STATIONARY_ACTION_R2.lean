import DOC_ORIGINAL_ACTUAL_TAIL_R2
import DOC_STATIONARY_CLOCK_R2
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

namespace Classification.StationaryAction

/-- Compact brackets use the directed cover by chronological diamonds of the
same oriented line. The empty compact set is included, without choosing one
of its points or requiring a nonempty finite subcover. -/
theorem compact_between_actual_line {X : Type*} [TopologicalSpace X]
    (γ : ℝ → X) (ltX : X → X → Prop)
    (trans : ∀ ⦃x y z⦄, ltX x y → ltX y z → ltX x z)
    (line : ∀ ⦃a b⦄, a < b → ltX (γ a) (γ b))
    (futureOpen : ∀ x, IsOpen {y | ltX x y})
    (pastOpen : ∀ y, IsOpen {x | ltX x y})
    (K : Set X) (hK : IsCompact K)
    (pointwise : ∀ x ∈ K, ∃ a b, ltX (γ a) x ∧ ltX x (γ b)) :
    ∃ a b, ∀ x ∈ K, ltX (γ a) x ∧ ltX x (γ b) := by
  let U : ℝ × ℝ → Set X := fun p => {x | ltX (γ p.1) x} ∩ {x | ltX x (γ p.2)}
  have hopen : ∀ p, IsOpen (U p) := fun p => (futureOpen (γ p.1)).inter (pastOpen (γ p.2))
  have hsub : K ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨a, b, ha, hb⟩ := pointwise x hx
    exact Set.mem_iUnion.mpr ⟨(a, b), ha, hb⟩
  have enlarge (p q : ℝ × ℝ) (h0 : q.1 ≤ p.1) (h1 : p.2 ≤ q.2) : U p ⊆ U q := by
    intro x hx
    change ltX (γ p.1) x ∧ ltX x (γ p.2) at hx
    change ltX (γ q.1) x ∧ ltX x (γ q.2)
    constructor
    · rcases lt_or_eq_of_le h0 with hlt | heq
      · exact trans (line hlt) hx.1
      · rw [heq]
        exact hx.1
    · rcases lt_or_eq_of_le h1 with hlt | heq
      · exact trans hx.2 (line hlt)
      · rw [← heq]
        exact hx.2
  have hdir : Directed (· ⊆ ·) U := by
    intro p q
    exact ⟨(min p.1 q.1, max p.2 q.2), enlarge p _ (min_le_left _ _) (le_max_left _ _),
      enlarge q _ (min_le_right _ _) (le_max_right _ _)⟩
  obtain ⟨p, hp⟩ := hK.elim_directed_cover U hopen hsub hdir
  exact ⟨p.1, p.2, fun x hx => hp hx⟩

/-- Compact preimages for the actual orbit relation map, once the same stationary
line has bracketed the two compact endpoint projections. The bracket lemma
below yields the input interval; no causal hypothesis goes into this topology step. -/
theorem compact_orbit_pair_preimage {X : Type*} [TopologicalSpace X] [T2Space X]
    (flow : ℝ → X → X) (hf : Continuous (fun q : ℝ × X => flow q.1 q.2))
    (C : Set (X × X)) (hC : IsCompact C) (lo hi : ℝ)
    (bounds : ∀ t x, (x, flow t x) ∈ C → t ∈ Set.Icc lo hi) :
    IsCompact ((fun q : ℝ × X => (q.2, flow q.1 q.2)) ⁻¹' C) := by
  have hmap : Continuous (fun q : ℝ × X => (q.2, flow q.1 q.2)) :=
    continuous_snd.prodMk hf
  have hB : IsCompact (Set.Icc lo hi ×ˢ (Prod.fst '' C)) :=
    isCompact_Icc.prod (hC.image continuous_fst)
  refine hB.of_isClosed_subset (hC.isClosed.preimage hmap) ?_
  intro q hq
  change (q.2, flow q.1 q.2) ∈ C at hq
  exact ⟨bounds q.1 q.2 hq, ⟨(q.2, flow q.1 q.2), hq, rfl⟩⟩

/-- The two translated same-line chronology comparisons simultaneously bound
the elapsed group time. `ordered` is obtained from the oriented timelike end
line and chronology, not from monotonicity of an arbitrary cut time. -/
theorem time_between_cut_brackets {X : Type*} (γ : ℝ → X) (ltX : X → X → Prop)
    (trans : ∀ ⦃x y z⦄, ltX x y → ltX y z → ltX x z)
    (ordered : ∀ ⦃a b⦄, ltX (γ a) (γ b) → a < b)
    (flow : ℝ → X → X)
    (preserves : ∀ t ⦃x y⦄, ltX x y → ltX (flow t x) (flow t y))
    (line : ∀ t a, flow t (γ a) = γ (a + t))
    {x : X} {t a₁ b₁ a₂ b₂ : ℝ}
    (hx₀ : ltX (γ a₁) x) (hx₁ : ltX x (γ b₁))
    (hy₀ : ltX (γ a₂) (flow t x)) (hy₁ : ltX (flow t x) (γ b₂)) :
    t ∈ Set.Icc (a₂ - b₁) (b₂ - a₁) := by
  have h₀ := preserves t hx₀
  have h₁ := preserves t hx₁
  rw [line t a₁] at h₀
  rw [line t b₁] at h₁
  have hup := ordered (trans h₀ hy₁)
  have hdown := ordered (trans hy₀ h₁)
  have hlo : a₂ - b₁ < t := (sub_lt_iff_lt_add).2 (by simpa only [add_comm t b₁] using hdown)
  have hhi : t < b₂ - a₁ := (lt_sub_iff_add_lt).2 (by simpa only [add_comm t a₁] using hup)
  exact ⟨hlo.le, hhi.le⟩

/-- The full compact-preimage reduction used on the genuine stationary flow:
both endpoint projections are compact, and the common end line must bracket
each of those compact sets in its own actual chronological relation. -/
theorem compact_orbit_map_of_line_brackets {X : Type*} [TopologicalSpace X] [T2Space X]
    (γ : ℝ → X) (ltX : X → X → Prop)
    (trans : ∀ ⦃x y z⦄, ltX x y → ltX y z → ltX x z)
    (ordered : ∀ ⦃a b⦄, ltX (γ a) (γ b) → a < b)
    (flow : ℝ → X → X) (hf : Continuous (fun q : ℝ × X => flow q.1 q.2))
    (preserves : ∀ t ⦃x y⦄, ltX x y → ltX (flow t x) (flow t y))
    (line : ∀ t a, flow t (γ a) = γ (a + t))
    (bracket : ∀ K : Set X, IsCompact K → ∃ a b, ∀ x ∈ K, ltX (γ a) x ∧ ltX x (γ b))
    (C : Set (X × X)) (hC : IsCompact C) :
    IsCompact ((fun q : ℝ × X => (q.2, flow q.1 q.2)) ⁻¹' C) := by
  obtain ⟨a₁, b₁, hx⟩ := bracket (Prod.fst '' C) (hC.image continuous_fst)
  obtain ⟨a₂, b₂, hy⟩ := bracket (Prod.snd '' C) (hC.image continuous_snd)
  refine compact_orbit_pair_preimage flow hf C hC (a₂ - b₁) (b₂ - a₁) ?_
  intro t x hmem
  have h₁ := hx x ⟨(x, flow t x), hmem, rfl⟩
  have h₂ := hy (flow t x) ⟨(x, flow t x), hmem, rfl⟩
  exact time_between_cut_brackets γ ltX trans ordered flow preserves line h₁.1 h₁.2 h₂.1 h₂.2

end Classification.StationaryAction

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Non-ordering on the actual stationary end line would close a chronological
cycle in the same actual spacetime. No chronology is replaced by t-order. -/
theorem actualEndLine_ordered (g : MetricField M) (V : (x : M) → TVec x)
    (γ : ℝ → M)
    (strictLine : ∀ ⦃a b⦄, a < b → Chronological g V (γ a) (γ b))
    (noCycle : ∀ s, ¬ Chronological g V (γ s) (γ s)) {a b : ℝ}
    (hab : Chronological g V (γ a) (γ b)) : a < b := by
  rcases lt_trichotomy a b with h | h | h
  · exact h
  · subst b
    exact False.elim (noCycle a hab)
  · exact False.elim (noCycle a (hab.trans (strictLine h)))

/-- Transfer genuine one-piece endpoint openness to the existing chain-based
chronology. The only geometric obligation here is the actual endpoint lemma for
`TimelikePiece`; no global causal result is posited. -/
theorem actualChronological_futureOpen (g : MetricField M) (V : (x : M) → TVec x)
    (oneOpen : ∀ q, IsOpen {p | TimelikePiece g V q p}) (x : M) :
    IsOpen {p | Chronological g V x p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change Relation.TransGen (TimelikePiece g V) x p at hp
  cases hp with
  | single h =>
    exact Filter.mem_of_superset ((oneOpen x).mem_nhds h) (fun _ h' => Relation.TransGen.single h')
  | @tail q p h hlast =>
    exact Filter.mem_of_superset ((oneOpen q).mem_nhds hlast) (fun _ h' => Relation.TransGen.tail h h')

theorem actualChronological_pastOpen (g : MetricField M) (V : (x : M) → TVec x)
    (oneOpen : ∀ q, IsOpen {p | TimelikePiece g V p q}) (x : M) :
    IsOpen {p | Chronological g V p x} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change Relation.TransGen (TimelikePiece g V) p x at hp
  refine Relation.TransGen.head_induction_on
    (motive := fun q _ => {p | Chronological g V p x} ∈ nhds q) hp ?_ ?_
  · intro q h
    exact Filter.mem_of_superset ((oneOpen x).mem_nhds h) (fun _ h' => Relation.TransGen.single h')
  · intro q z h hz _
    exact Filter.mem_of_superset ((oneOpen z).mem_nhds h) (fun _ h' => Relation.TransGen.head h' hz)

def stationaryRestriction (φ : StationaryFlow M) (D : Set M)
    (stays : ∀ (t : ℝ) ⦃x⦄, x ∈ D → φ.eval t x ∈ D) (t : ℝ) (x : D) : D :=
  ⟨φ.eval t x.val, stays t x.property⟩

/-- Properness of the real restricted stationary map from the true geometric
predecessors: the same end line, actual chronology and ambient continuity.
`D` is instantiated with the already defined selected end's D∞, never an
alternative arbitrary representative of the asymptotic saturation. -/
theorem actualStationaryOrbitMap_compact_preimage [T2Space M]
    (g : MetricField M) (V : (x : M) → TVec x) (φ : StationaryFlow M) (D : Set M)
    (stays : ∀ (t : ℝ) ⦃x⦄, x ∈ D → φ.eval t x ∈ D)
    (joint : Continuous (fun q : ℝ × M => φ.eval q.1 q.2))
    (preserves : ∀ t ⦃x y⦄, Chronological g V x y → Chronological g V (φ.eval t x) (φ.eval t y))
    (γ : ℝ → D)
    (line : ∀ t a, stationaryRestriction φ D stays t (γ a) = γ (a + t))
    (strictLine : ∀ ⦃a b⦄, a < b → Chronological g V (γ a).val (γ b).val)
    (noCycle : ∀ a, ¬ Chronological g V (γ a).val (γ a).val)
    (hasBracket : ∀ x : D, ∃ a b, Chronological g V (γ a).val x.val ∧ Chronological g V x.val (γ b).val)
    (futureOpen : ∀ x, IsOpen {y | Chronological g V x y})
    (pastOpen : ∀ y, IsOpen {x | Chronological g V x y})
    (C : Set (D × D)) (hC : IsCompact C) :
    IsCompact ((fun p : ℝ × D => (p.2, stationaryRestriction φ D stays p.1 p.2)) ⁻¹' C) := by
  let rel : D → D → Prop := fun p q => Chronological g V p.val q.val
  have trans : ∀ ⦃x y z⦄, rel x y → rel y z → rel x z :=
    fun _ _ _ h k => Relation.TransGen.trans h k
  have recent : ∀ q : D, IsOpen {x | rel q x} := fun q =>
    (futureOpen q.val).preimage continuous_subtype_val
  have prior : ∀ q : D, IsOpen {x | rel x q} := fun q =>
    (pastOpen q.val).preimage continuous_subtype_val
  have hj : Continuous (fun q : ℝ × D => stationaryRestriction φ D stays q.1 q.2) := by
    apply Continuous.subtype_mk
    exact joint.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have transfer : ∀ t ⦃x y⦄, rel x y → rel (stationaryRestriction φ D stays t x) (stationaryRestriction φ D stays t y) :=
    fun t _ _ h => preserves t h
  have order : ∀ ⦃a b⦄, rel (γ a) (γ b) → a < b :=
    by
      intro a b h
      exact actualEndLine_ordered g V (fun t => (γ t).val) strictLine noCycle (a := a) (b := b) h
  refine Classification.StationaryAction.compact_orbit_map_of_line_brackets γ rel trans order
    (stationaryRestriction φ D stays) hj transfer line ?_ C hC
  intro K hK
  exact Classification.StationaryAction.compact_between_actual_line γ rel trans strictLine recent prior
    K hK (fun x _ => hasBracket x)

end EMClassification

open Set

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Apply the compact stationary-action proof to the same original exterior
of H. The only remaining input is openness of the true original point
future and past; no common line, bracket or compact-return hypothesis is added. -/
theorem ClassificationInput.actualOrbitCompactPreimages_of_chronoOpen
    (H : ClassificationInput (M:=M) (S:=S))
    (futureOpen : ∀ q, IsOpen {p | Chronological H.g H.timeDirection q p})
    (pastOpen : ∀ q, IsOpen {p | Chronological H.g H.timeDirection p q})
    (C : Set (H.outside × H.outside)) (hC : IsCompact C) :
    IsCompact ((fun p : ℝ × H.outside =>
      (p.2,stationaryRestriction H.flow H.outside H.outside_stationary p.1 p.2)) ⁻¹' C) := by
  let _ : T2Space M := H.hausdorff
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  let q := H.selectedEnd.ι x
  have hq : q ∈ endTail H.selectedEnd.ι H.R := ⟨x,hx,rfl⟩
  let γ : ℝ → H.outside := H.originalTailStationaryLine q hq
  have hline (t a : ℝ) : stationaryRestriction H.flow H.outside H.outside_stationary t (γ a) = γ (a+t) := by
    apply Subtype.ext
    change H.flow.eval t (H.flow.eval a q) = H.flow.eval (a+t) q
    rw [← H.flow.add, add_comm t a]
  have hstrict : ∀ ⦃a b : ℝ⦄, a < b → Chronological H.g H.timeDirection (γ a).val (γ b).val := by
    intro a b hab
    exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator q (H.futureGeneratorOnOriginalTailOrbit hq) hab
  have hno (a : ℝ) : ¬ Chronological H.g H.timeDirection (γ a).val (γ a).val :=
    H.outside_chronological_irrefl (γ a)
  have hbracket (p : H.outside) : ∃ a b : ℝ,
      Chronological H.g H.timeDirection (γ a).val p.val ∧
      Chronological H.g H.timeDirection p.val (γ b).val := by
    have ⟨hPast,hFuture⟩ := H.chronoOriginalTail_eq_sameLine x hx
    have hp := p.property
    change p.val ∈ chronoPast H.g H.timeDirection (saturation H.flow (endTail H.selectedEnd.ι H.R)) ∩
      chronoFuture H.g H.timeDirection (saturation H.flow (endTail H.selectedEnd.ι H.R)) at hp
    rw [hPast,hFuture] at hp
    obtain ⟨_,⟨b,rfl⟩,hb⟩ := hp.1
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := hp.2
    exact ⟨a,b,ha,hb⟩
  exact actualStationaryOrbitMap_compact_preimage H.g H.timeDirection H.flow H.outside
    H.outside_stationary H.flow_smooth.continuous H.stationary_chronological γ hline hstrict hno hbracket
    futureOpen pastOpen C hC

end EMClassification

#print axioms Classification.StationaryAction.compact_between_actual_line
#print axioms Classification.StationaryAction.compact_orbit_pair_preimage
#print axioms Classification.StationaryAction.time_between_cut_brackets
#print axioms Classification.StationaryAction.compact_orbit_map_of_line_brackets
#print axioms EMClassification.actualEndLine_ordered
#print axioms EMClassification.actualStationaryOrbitMap_compact_preimage
#print axioms EMClassification.ClassificationInput.actualOrbitCompactPreimages_of_chronoOpen
