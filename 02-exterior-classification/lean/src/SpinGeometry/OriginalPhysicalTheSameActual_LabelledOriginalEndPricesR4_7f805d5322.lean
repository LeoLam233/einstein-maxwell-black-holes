import C30RSeatSpin.OriginalPhysicalTheSameOrbitEndRosterAndLiteralDoubleChartsProduceTheCompleteNativeHeightBookR3
import C30RSeatSpin.OriginalPhysicalTheActualSignedDiracCutReceivesAllOfItsOriginalEndPricesFromTheSameLiteralPositiveHalfR4

/-! The actual noncompact Dirac double has only the genuine unbounded
original end labels and their reflected copies. Its one proper height
and all the inputs for the measured exhaustion are now produced from
these actual collars, with the same original positive-half tensor
data. The compact seam is not reintroduced as a fictitious end. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology MeasureTheory Tod4 SpinClifford SpinEnd RestHarmonic
open EMClassification.Tod3.C30RSeatFlux
open scoped Topology Manifold ContDiff ENNReal BigOperators
noncomputable section
set_option autoImplicit false

universe u v w a
variable {X : Type u} {Q : Type v} {I : Type w} {Y : I→Type a}
  [TopologicalSpace X] [TopologicalSpace Q] [Fintype I]
  [∀i,TopologicalSpace (Y i)] [∀i,CompactSpace (Y i)]
  [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] [Nonempty Q]
  {b : X→ℝ}
local notation "B" => ActualSpinCompactHeightDouble b
local notation "U" => actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
local notation "Uo" => actual_spin_the_true_signed_height_makes_the_genuine_positive_sheet_open b

set_option maxHeartbeats 13000000 in
theorem the_same_actual_logarithmic_roster_produces_one_whole_measured_dirac_height_and_all_its_labelled_prices_from_the_original_open_half_alone
    (bc : Continuous b) (bn : ∀x,0≤b x) [Nonempty U]
    [mB : MeasurableSpace B] [boB : BorelSpace B] [scB : SecondCountableTopology B]
    [nB : Nonempty B] [T2Space B] [LocallyCompactSpace B]
    (e₀ : (b ⁻¹' Ioi (0:ℝ) : Set X)≃ₜ Q)
    (A : ActualSpatialMetricAtlas B) (P : ActualSpatialMetricAtlas Q)
    (C : ∀i,ActualTopologicalProductCollar Q (Y i)) (d : I→ℝ)
    (lower : ∀ i,(C i).lower<d i) (dp : ∀i,0≤d i)
    (ε : I→ℝ) (εp : ∀i,0<ε i)
    (away : ∀i,∀x∈((C i).U:Set Q),ε i≤b (e₀.symm x).val)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U:Set Q) ((C j).U:Set Q)))
    (F : ActualC30RMarkedSpinLift A) (Fhalf : ActualC30RMarkedSpinLift P)
    (E Z : RestActualSpatialDivergenceField P) :
    let e : U≃ₜ Q := (actualSpinTrueOpenHalfIdentifiesExactlyTheOriginalOpenSection b bc bn).trans e₀
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    let Cx := fun i=>actualSpinOldOrbitCollarOnTheSameFilledOpenHalf bc e₀ (C i) (ε i) (εp i) (away i)
    let far (i : I) (x : X) (hx : x∈(Cx i).U) : 0<b x :=
      (((actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
        bc e₀ (C i) (ε i) (εp i) (away i)).1 x).mp hx).choose
    let G := fun k : Bool×I=>actualSpinTheOriginalUnboundedEndOnItsSignedGraph bc bn (Cx k.2) (far k.2) k.1
    let L := fun i=>actualSpinRawOriginalCollarClock (C i)
    letI : ChartedSpace SpaceModel B := A.actualSamePhysicalChartedSpace
    letI : ChartedSpace SpaceModel Q := P.actualSamePhysicalChartedSpace
    IsCompact (originalDistinctAngularEndCut Cx d (Finset.univ : Finset I)) →
    IsManifold CutModel ∞ B → IsManifold CutModel ∞ Q →
    ∀(hp : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e P p)
      (hm : ∀p : U,A.metric p.val=P.metric (e p)),
    (∀p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
      (actualSpinOriginalChartInThePositiveHalf U Uo e P p)) →
    (∀p : U,F.coframe p.val=Fhalf.coframe (e p)) →
    (∀i,ContMDiffOn CutModel RModel ∞ (L i) (C i).U) →
    (∀i,∃ (T V Grad Emax Zmax Rmax : ℝ),0≤V ∧
      (∀s≥T,P.volume {q|q∈(C i).U ∧ L i q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
      ∀q∈(C i).U,T≤L i q→
        let w := Fhalf.nativeScalarGradient q (L i ∘ (P.chart q).symm) (P.chart q q)
        SpinClifford.dot w w≤Grad ∧ |E.pairing (L i) q|≤Emax ∧ |Z.pairing (L i) q|≤Zmax ∧
          |actualNativeFullScalarCurvature (P.metric q) (P.chart q q)|≤Rmax) →
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e P hp hm E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e P hp hm Z
    ∃ D : ActualSpinEndHeightCover B (Bool×I),
      (∀k,D.tail k=(actualSpinTrueOpenTailAbovePhysicalHeight (G k) (d k.2) : Set B)) ∧
      (∀k,D.depth k=actualSpinNativeSmoothCutHeightProfile (d k.2) ∘ actualSpinRawOriginalCollarClock (G k)) ∧
      (∀x,D.height (ρ x)=D.height x) ∧
      (∀k,∃(reflected : Bool) (j : Bool×I) (T : ℝ),∀x∈D.tail k,T≤D.depth k x→
        (if reflected then ρ else Homeomorph.refl B) x∈U∩D.tail j) ∧
      ∃ V≥0,
        (∀ (k : Bool×I) (n : ℕ),2≤n→
          (@ActualSpatialMetricAtlas.volume B inferInstance mB boB nB scB A) {x : B|x∈U ∧ x∈D.tail k ∧ D.height x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal V) ∧
        (∀k,∃ T C : ℝ,∀x∈U∩D.tail k,T≤D.height x→
          |actualNativeFullScalarCurvature (A.metric x) (A.chart x x)|≤C) ∧
        (∀k,∃ T G : ℝ,∀x∈U∩D.tail k,T≤D.height x→F.physicalScalarGradientLength D.height x≤G) ∧
        (∀k,∃ G≥0,∀ᶠ x in D.markedEndFilter k,∀h:x∈U,
          |E'.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤G ∧
          |Z'.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤G) := by
  classical
  intro e ρ Cx far G L
  letI : ChartedSpace SpaceModel B := A.actualSamePhysicalChartedSpace
  letI : ChartedSpace SpaceModel Q := P.actualSamePhysicalChartedSpace
  intro K HM HQ hp hm hn frame raw price E' Z'
  letI : IsManifold CutModel ∞ B := HM
  letI : IsManifold CutModel ∞ Q := HQ
  obtain ⟨D,Dt,Dw,even,_,_⟩ :=
    actual_spin_the_same_unbounded_orbit_collars_and_literal_signed_charts_supply_the_whole_native_radial_height
      bc bn e₀ A P C d lower dp ε εp away sep K HM HQ hp hn raw
  let proj := actualSpinProjectCompactHeightDouble b
  let eh := actualSpinTrueOpenHalfIdentifiesExactlyTheOriginalOpenSection b bc bn
  have xRead (i : I) := actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
    bc e₀ (C i) (ε i) (εp i) (away i)
  have inside (i : I) (p : U) : proj p.val∈(Cx i).U ↔ e p∈(C i).U := by
    constructor
    · intro hx
      obtain ⟨g,h⟩:=((xRead i).1 (proj p.val)).mp hx
      exact h
    · intro h
      exact ((xRead i).1 (proj p.val)).mpr ⟨(eh p).property,h⟩
  have owned (k : Bool×I) (x : B) :
      x∈D.tail k↔∃a:x∈(G k).U,d k.2<actualSpinRawOriginalCollarClock (G k) x := by
    rw [Dt k]
    constructor
    · intro h
      obtain ⟨a,dep⟩:=(actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (G k) (d k.2) x).mp h
      refine ⟨a,?_⟩
      rwa [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ a]
    · rintro ⟨a,h⟩
      apply (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (G k) (d k.2) x).mpr
      refine ⟨a,?_⟩
      rwa [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ a] at h
  have rawPos (i : I) (p : U) (h : p.val∈(G (false,i)).U) :
      actualSpinRawOriginalCollarClock (G (false,i)) p.val=L i (e p) := by
    have hx : proj p.val∈(Cx i).U := h.2
    have q : e p∈(C i).U := (inside i p).mp hx
    rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ h,
      actual_spin_the_two_lifted_physical_end_charts_read_the_same_original_radius_and_angle]
    unfold L
    rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ q,
      (xRead i).2 (proj p.val) hx (eh p).property q]
    have sameQ : e₀ ⟨proj p.val,(eh p).property⟩=e p := rfl
    exact congrArg (fun x : (C i).U=>((C i).coordinates x).2.val) (Subtype.ext sameQ)
  have posTail (i : I) (x : B) : x∈D.tail (false,i)↔
      ∃h:x∈U,e ⟨x,h⟩∈(C i).U ∧ d i<L i (e ⟨x,h⟩) := by
    constructor
    · intro hx
      obtain ⟨h,r⟩:=(owned (false,i) x).mp hx
      let p : U := ⟨x,h.1⟩
      exact ⟨p.property,(inside i p).mp h.2,r.trans_eq (rawPos i p h)⟩
    · rintro ⟨hx,q,h⟩
      let p : U := ⟨x,hx⟩
      have xG : x∈(G (false,i)).U := ⟨hx,(inside i p).mpr q⟩
      exact (owned (false,i) x).mpr ⟨xG,h.trans_eq (rawPos i p xG).symm⟩
  have negative (i : I) : Disjoint U (D.tail (true,i)) := by
    apply Set.disjoint_left.mpr
    intro x px hx
    have h : 0< -(actualSpinSignedCompactHeightDouble b x) := ((owned (true,i) x).mp hx).choose.1
    have pp : 0<actualSpinSignedCompactHeightDouble b x := px
    exact (not_lt_of_ge pp.le) (neg_pos.mp h)
  have profile (i : I) (p : U) (h:p.val∈D.tail (false,i)) :
      D.depth (false,i) p.val=actualSpinNativeSmoothCutHeightProfile (d i) (L i (e p)) := by
    rw [Dw (false,i)]
    change actualSpinNativeSmoothCutHeightProfile (d i) (actualSpinRawOriginalCollarClock (G (false,i)) p.val)=_
    rw [rawPos i p ((owned (false,i) p.val).mp h).choose]
  have sepX : Pairwise (fun i j=>Disjoint ((Cx i).U:Set X) ((Cx j).U:Set X)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨p,h⟩:=((xRead i).1 x).mp hi
    obtain ⟨_,k⟩:=((xRead j).1 x).mp hj
    exact Set.disjoint_left.mp (sep ne) h k
  have swap := (actual_spin_the_real_untruncated_double_has_its_labelled_unbounded_physical_ends_and_exact_same_true_compact_complement
    bc bn Cx far sepX).2.1
  have carry (k : Bool×I) : ∃(need : Bool) (j : Bool×I) (T : ℝ),∀x∈D.tail k,T≤D.depth k x→
      (if need then ρ else Homeomorph.refl B) x∈U∩D.tail j := by
    obtain ⟨m,i⟩:=k
    cases m
    · exact ⟨false,(false,i),0,fun x h _=>⟨((posTail i x).mp h).choose,h⟩⟩
    · refine ⟨true,(false,i),0,fun x h _=>?_⟩
      obtain ⟨inG,dep⟩:=(owned (true,i) x).mp h
      obtain ⟨inc,r⟩:=swap (true,i) x
      have outG : ρ x∈(G (false,i)).U := inc.mpr inG
      have read : actualSpinRawOriginalCollarClock (G (false,i)) (ρ x)=actualSpinRawOriginalCollarClock (G (true,i)) x := r
      exact ⟨outG.1,(owned (false,i) (ρ x)).mpr ⟨outG,dep.trans_eq read.symm⟩⟩
  exact ⟨D,Dt,Dw,even,carry,
    the_actual_signed_dirac_cut_uses_the_same_positive_physical_end_measures_gradients_currents_and_curvature
      A P F Fhalf U Uo e hp hm frame E Z D (fun i=>(C i).U) L d dp posTail negative profile price⟩

#print axioms the_same_actual_logarithmic_roster_produces_one_whole_measured_dirac_height_and_all_its_labelled_prices_from_the_original_open_half_alone
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
