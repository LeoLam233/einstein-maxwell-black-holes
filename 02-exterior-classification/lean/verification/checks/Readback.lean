import Reduction
import EndApplication
import Coverage
import Spin
import Representative
import Barriers

/-! Acceptance tests, outside the production import closure. Read the revised
paper at the level of sets in the original ambient manifold. The new public
proofs themselves supply the classification and both model witnesses. -/
namespace EMClassification.ReleaseTests
open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The two strict inequalities in the revised (iii). -/
def cutClause (H : ClassificationInput (M:=M) (S:=S)) : Prop :=
  ∃ R : Fin H.endCount → ℝ, (∀ i, (H.finiteEnds i).R₀ < R i) ∧
    IsCompact (closure (Set.range H.cut.inclusion) \
      ⋃ i, (H.finiteEnds i).ι '' {x : SpaceModel | R i < ‖x‖})

theorem literal_compact (H : ClassificationInput (M:=M) (S:=S)) :
    cutClause H ↔ H.OriginalMarkedCofinalCore := Iff.rfl

theorem both_descriptions (H : ClassificationInput (M:=M) (S:=S)) :
    (cutClause H ↔ OriginalCutEnds.allDirectionsListed H) ∧
    (cutClause H ↔ H.HasOneOriginalClosedPhysicalAFDecomposition) ∧
    (cutClause H ↔ C30RAudit.allDirectionsListed H) ∧
    (cutClause H ↔ C30RAudit.noInnerEscape H) := by
  have ha : cutClause H ↔ H.HasOneOriginalClosedPhysicalAFDecomposition :=
    H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core.symm
  exact ⟨(OriginalCutEnds.hypothesis_iii_iff_cofinal_core H).symm, ha,
    ha.trans (C30RAudit.closed_iff_all_directions H), ha.trans (C30RAudit.exact_compactness H)⟩

theorem all_later_truncations (H : ClassificationInput (M:=M) (S:=S))
    (h : cutClause H) :
    ∃ R : Fin H.endCount → ℝ, (∀ i, (H.finiteEnds i).R₀ < R i) ∧
      ∀ b : Fin H.endCount → ℝ, (∀ i, R i ≤ b i) →
        IsCompact (closure (Set.range H.cut.inclusion) \
          ⋃ i, (H.finiteEnds i).ι '' {x : SpaceModel | b i < ‖x‖}) :=
  H.original_marked_cofinal_core_extends_to_all_later_cutoffs h

/-- Recheck the forward family, including the original end count, parameters,
physical fields, centre charges and horizon regimes. No chosen clock is input. -/
theorem forward_expanded (H : ClassificationInput (M:=M) (S:=S)) (h : cutClause H) :
    ∃ out : TopologicalEnd (OrbitSpace H.flow H.outside),
    IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι out ∧
    ∃ k : ℕ, 0 < k ∧ Nonempty (Fin k ≃ InnerEnds H.flow H.outside out) ∧
    ∃ (qe qm m scale : ℝ) (D : MetricField M), ChargesFrom H D qe qm ∧ ReadsRestMassAt H m scale ∧
      ((k = 1 ∧ ∃ (p : KNParameters) (θ : ℝ),
        MatchesElectricKNAt H p scale θ ∧ p.CalibratesAngularMomentum ∧ p.GeometricEndDegeneracy ∧
        p.mass = m ∧ qe = p.electric * Real.cos θ ∧ qm = p.electric * Real.sin θ) ∨
       (2 ≤ k ∧ ∃ (P : MPCenters k) (θ : ℝ) (f : ChartDiffeo H.outside (MPregion P)),
         MatchesMPInAt H P scale θ f ∧ P.GeometricEndDegeneracy ∧ MPPhysicalCenterCharges H P θ f D ∧
         m = ∑ i, P.mass i ∧ qe = m * Real.cos θ ∧ qm = m * Real.sin θ)) :=
  c30r_exterior_classification.{u,v}.1 M S H ((both_descriptions H).1.mp h)

/-- The end estimates themselves and the stronger shared-data audit run are two
existences. In the second, all the simultaneous measurements live on one roster. -/
theorem complete_readback (H : ClassificationInput (M:=M) (S:=S)) (h : cutClause H) :
    ExteriorClassificationConclusion H ∧ C30RAudit.readout H ∧
    (∃! k : ℕ, 0 < k ∧ C30RAudit.Counts H k) ∧
    ∀ τ, Tod4.estimatesFor H τ false ∧ Tod4.estimatesFor H τ true := by
  have h₀ : ExteriorClassificationConclusion H := forward_expanded H h
  refine ⟨h₀, C30RAudit.from_statement H h₀,
    C30RAudit.unique_positive_count H ((both_descriptions H).2.2.2.mp h), ?_⟩
  intro τ
  let : T2Space M := H.hausdorff
  let : SecondCountableTopology M := H.secondCountable
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  exact ⟨Tod4.c30r_end_estimates_from_hypothesis_iii H ((both_descriptions H).1.mp h) τ,
    (Tod4.audit_joint_from_original H ((both_descriptions H).2.1.mp h) τ).2⟩

def realizedClause (A : AmbientRealization) : Prop :=
  letI := A.ambientTopology
  letI := A.cutTopology
  letI := A.ambientCharts
  letI := A.cutCharts
  letI := A.ambientManifold
  letI := A.cutManifold
  cutClause A.data

theorem reverse_with_readback :
    (∀ p : KNParameters, ∃ A : AmbientRealization,
      A.hasInnerEndCount 1 ∧ A.readsKN p ∧ realizedClause A ∧ C30RAudit.recovers A 1) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ P : MPCenters k, ∃ A : AmbientRealization,
      A.hasInnerEndCount k ∧ A.readsMP P ∧ realizedClause A ∧ C30RAudit.recovers A k) := by
  have orig := c30r_exterior_classification.{0,0}.2
  constructor
  · intro p
    obtain ⟨A, count, reads, ways⟩ := orig.1 p
    have core := A.all_original_ends_iff_compact_cut.mp ways
    exact ⟨A, count, reads, core, C30RAudit.round_trip A count core⟩
  · intro k hk P
    obtain ⟨A, count, reads, ways⟩ := orig.2 k hk P
    have core := A.all_original_ends_iff_compact_cut.mp ways
    exact ⟨A, count, reads, core, C30RAudit.round_trip A count core⟩

/-- Check the new forward statement and both estimate tests on exactly the
ambient witness returned by either converse. This also excludes vacuity. -/
def supports (A : AmbientRealization) (k : ℕ) : Prop :=
  letI := A.ambientTopology
  letI := A.cutTopology
  letI := A.ambientCharts
  letI := A.cutCharts
  letI := A.ambientManifold
  letI := A.cutManifold
  cutClause A.data ∧ OriginalCutEnds.allDirectionsListed A.data ∧
    (∀ l, C30RAudit.Counts A.data l ↔ l = k) ∧
    ExteriorClassificationConclusion A.data ∧ C30RAudit.readout A.data ∧
    ∀ τ, Tod4.estimatesFor A.data τ false ∧ Tod4.estimatesFor A.data τ true

theorem realize_and_recheck (A : AmbientRealization) (k : ℕ)
    (count : A.hasInnerEndCount k) (hc : realizedClause A) : supports A k := by
  let := A.ambientTopology
  let := A.cutTopology
  let := A.ambientCharts
  let := A.cutCharts
  let := A.ambientManifold
  let := A.cutManifold
  have h : cutClause A.data := hc
  have ck : C30RAudit.Counts A.data k := count
  obtain ⟨classified,readings,_,all⟩ := complete_readback A.data h
  exact ⟨h,(both_descriptions A.data).1.mp h,
    fun l => ⟨fun c => C30RAudit.same_k A.data c ck,fun eq => eq.symm ▸ ck⟩,
    classified,readings,all⟩

/-- No model or realization datum is supplied. Charge signs are unrestricted
and equality in the discriminant is allowed. -/
theorem realize_dyonic_parameters (m a qe qm : ℝ)
    (hm : 0 < m) (ha : 0 ≤ a) (disc : a^2 + qe^2 + qm^2 ≤ m^2) :
    ∃ A : AmbientRealization, supports A 1 ∧
      letI := A.ambientTopology
      letI := A.cutTopology
      letI := A.ambientCharts
      letI := A.cutCharts
      letI := A.ambientManifold
      letI := A.cutManifold
      ∃ pe : KNParameters, pe.mass = m ∧ pe.spin = a ∧ pe.magnetic = 0 ∧
        pe.electric = Real.sqrt (qe^2+qm^2) ∧
        ∃ scale θ : ℝ, MatchesElectricKNAt A.data pe scale θ ∧
          pe.GeometricEndDegeneracy ∧ ReadsRestMassAt A.data m scale ∧
          OriginalCharges A.data qe qm ∧ qe = pe.electric * Real.cos θ ∧
          qm = pe.electric * Real.sin θ := by
  let p : KNParameters := ⟨m,a,qe,qm,hm,ha,by linarith only [disc]⟩
  obtain ⟨A,count,reads,h,_⟩ := reverse_with_readback.1 p
  exact ⟨A,realize_and_recheck A 1 count h,reads⟩

/-- Arbitrary injective centre positions and positive individual masses.
The same field and chart pay the total and individual charge readings. -/
theorem realize_distinct_centres (k : ℕ) (hk : 2 ≤ k)
    (x : Fin k → Spatial) (m : Fin k → ℝ) (pos : ∀ i, 0 < m i) (inj : Injective x) :
    ∃ A : AmbientRealization, supports A k ∧
      letI := A.ambientTopology
      letI := A.cutTopology
      letI := A.ambientCharts
      letI := A.cutCharts
      letI := A.ambientManifold
      letI := A.cutManifold
      let P : MPCenters k := ⟨x,m,pos,inj⟩
      ∃ (scale : ℝ) (h : ChartDiffeo A.data.outside (MPregion P)) (D : MetricField A.Ambient),
        MatchesMPInAt A.data P scale 0 h ∧ P.GeometricEndDegeneracy ∧
        ReadsRestMassAt A.data (∑ i, m i) scale ∧ ChargesFrom A.data D (∑ i, m i) 0 ∧
        MPPhysicalCenterCharges A.data P 0 h D := by
  obtain ⟨A,count,reads,h,_⟩ := reverse_with_readback.2 k hk ⟨x,m,pos,inj⟩
  exact ⟨A,realize_and_recheck A k count h,reads⟩

#print axioms realize_and_recheck
#print axioms realize_dyonic_parameters
#print axioms realize_distinct_centres
#check realize_dyonic_parameters
#check realize_distinct_centres

/-- Enter from the ordinary geometric presentation. The first alternative
already lists pairwise separated late tails. The second lists distinct
topological ends and derives this separation without changing the spacetime. -/
theorem from_geometric_data (D : GeometricData (M:=M) (S:=S))
    (ends : (∃ b, D.chosenRadii b) ∨ D.distinctEnds) :
    ∃ (b : Fin D.endCount → ℝ) (hb : D.chosenRadii b),
      let H := D.intoInput b hb
      H.g = D.g ∧ H.F = D.F ∧ H.T = D.T ∧ H.flow = D.flow ∧
      H.cut.inclusion = D.cut.inclusion ∧ H.selectedEnd.ι = D.selectedEnd.ι ∧
      H.outside = DInfinity D.g D.timeDirection D.flow D.selectedEnd.ι D.R ∧
      (∀ i : Fin D.endCount, (H.finiteEnds i).ι = (D.finiteEnds i).ι) ∧
      cutClause H ∧ ExteriorClassificationConclusion H ∧ C30RAudit.readout H ∧
      (∃! k : ℕ, 0 < k ∧ C30RAudit.Counts H k) ∧
      ∀ τ, Tod4.estimatesFor H τ false ∧ Tod4.estimatesFor H τ true := by
  obtain ⟨b,hb⟩ := ends.elim id D.can_choose
  let H := D.intoInput b hb
  have hc : H.HasOneOriginalClosedPhysicalAFDecomposition := D.closed_cover b hb
  have h : cutClause H := (both_descriptions H).2.1.mpr hc
  exact ⟨b,hb,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,h,complete_readback H h⟩

/-- No separation, distinctness, choice of components or additional compact
cover is supplied. A finite AF list and the literal compact remainder in D
suffice, even with redundant indices. Keep the distinguished end unchanged. -/
theorem from_literal_data (D : GeometricData (M:=M) (S:=S)) :
    ∃ H : ClassificationInput (M:=M) (S:=S), D.same_exterior H ∧
      cutClause H ∧ OriginalCutEnds.allDirectionsListed H ∧
      ExteriorClassificationConclusion H ∧ C30RAudit.readout H ∧
      (∃! k : ℕ, 0 < k ∧ C30RAudit.Counts H k) ∧
      ∀ τ, Tod4.estimatesFor H τ false ∧ Tod4.estimatesFor H τ true := by
  obtain ⟨H,hphys,hc⟩ := D.reduce
  have h : cutClause H := (both_descriptions H).2.1.mpr hc
  exact ⟨H,hphys,h,(both_descriptions H).1.mp h,complete_readback H h⟩

#print axioms from_literal_data
#check from_literal_data
#print axioms from_geometric_data
#print axioms literal_compact
#print axioms both_descriptions
#print axioms all_later_truncations
#print axioms forward_expanded
#print axioms complete_readback
#print axioms reverse_with_readback
#print cutClause
#check complete_readback
#check reverse_with_readback
end
end EMClassification.ReleaseTests

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

/-- Fresh use of the repaired theorem with every dependent index written out. -/
theorem checked_physical_shoulder
    {Q I : Type*} [TopologicalSpace Q] [Fintype I]
    {Y : I → Type*} [∀ i, TopologicalSpace (Y i)] {J : I → Type*}
    {K : Set Q} {d : K → ℝ}
    {A : ActualFillingOriginalInteriorAndTerminalCharts d Q (Sigma J) (ℝ × ℝ)}
    {L : (ℝ × (ℝ × ℝ)) ≃L[ℝ] SpaceModel}
    (R : C30RTod5ActualSameTruncationShellRoster A L I)
    (e : ∀ i, OpenPartialHomeomorph Q (ℝ × Y i)) (p : I → OpenPartialHomeomorph ℝ ℝ)
    (θ : ∀ i, J i → OpenPartialHomeomorph (Y i) (ℝ × ℝ))
    (labels : R.label = Sigma.fst)
    (dom : ∀ j, (A.terminal j).source = Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (i : I) (x : ActualFillingDouble d) (side : x.val.2 ∈ R.side i)
    (lo : R.lo i ≤ d x.val.2) (hi : d x.val.2 ≤ R.hi i) :
    ∃ (j : J i) (q : Bool × Q),
      x ∈ R.physicalRoom (.switch ⟨i,j⟩ q) ∧ (e i x.val.2.val).2 ∈ (θ i j).source :=
  c30rTod5_at_each_true_closed_shoulder_the_same_actual_physical_point_has_one_genuine_stationary_source_and_its_unchanged_angular_label
    R e p θ labels dom i x side lo hi
#print axioms checked_physical_shoulder
#check checked_physical_shoulder
end
end EMClassification.Tod4
