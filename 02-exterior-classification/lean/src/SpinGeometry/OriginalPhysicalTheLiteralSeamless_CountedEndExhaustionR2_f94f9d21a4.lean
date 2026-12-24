import C30RSeatSpin.OriginalPhysicalTheActualSeamlessPagesKeepTheOriginalCutAndEveryLiteralLogCoordinateR4
import C30RSeatSpin.OriginalPhysicalTheSameActualLogarithmicRosterProducesItsWholeMeasuredDiracExhaustionAndAllTheLabelledOriginalEndPricesR4

/-! A fixed seamless double and its already fixed positive-page geometry
receive the common proper height and all the measured original end
prices. In this branch the base compact cut is exactly the original
one, not another assumed compact remainder. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology MeasureTheory Tod4 SpinEnd SpinClifford RestHarmonic PairedGeometry
open scoped Topology ContDiff Manifold ENNReal
noncomputable section
set_option autoImplicit false

universe u v w
variable {Q : Type u} {I : Type v} {Y : I→Type w}
  [TopologicalSpace Q] [Nonempty Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
  [Fintype I] [∀i,TopologicalSpace (Y i)] [∀i,CompactSpace (Y i)]
local notation "b" => (actualSeamlessOriginalBoundaryHeight : Q→ℝ)
local notation "B" => ActualSpinCompactHeightDouble b
local notation "U" => actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
local notation "Uo" => actual_spin_the_true_signed_height_makes_the_genuine_positive_sheet_open b
local notation "e" => (actualSeamlessOriginalPositiveProjection : U≃ₜ Q)
local notation "ρ" => actualSpinTrueCompactHeightDoubleReflection b

set_option maxHeartbeats 13000000 in
theorem the_same_seamless_measured_physical_atlas_receives_one_dirac_exhaustion_from_its_literal_original_roster
    [Nonempty U] [mB : MeasurableSpace B] [boB : BorelSpace B]
    [scB : SecondCountableTopology B] [nB : Nonempty B] [T2Space B] [LocallyCompactSpace B]
    (A : ActualSpatialMetricAtlas B) (P : ActualSpatialMetricAtlas Q)
    (F : ActualC30RMarkedSpinLift A) (Fq : ActualC30RMarkedSpinLift P)
    (E Z : RestActualSpatialDivergenceField P)
    (C : ∀i,ActualTopologicalProductCollar Q (Y i)) (d : I→ℝ)
    (deep : ∀i,(C i).lower<d i) (dp : ∀i,0≤d i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U:Set Q) ((C j).U:Set Q)))
    (core : IsCompact (originalDistinctAngularEndCut C d (Finset.univ : Finset I)))
    (hp : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e P p)
    (hm : ∀p : U,A.metric p.val=P.metric (e p))
    (hn : ∀p : U,A.chart (ρ p.val)=(ρ : B≃ₜ B).toOpenPartialHomeomorph.trans
      (actualSpinOriginalChartInThePositiveHalf U Uo e P p))
    (frame : ∀p : U,F.coframe p.val=Fq.coframe (e p)) :
    let L := fun i=>actualSpinRawOriginalCollarClock (C i)
    let G := fun k : Bool×I=>actualSeamlessLiteralSignedLogCollar (C k.2) k.1
    letI : ChartedSpace SpaceModel B := A.actualSamePhysicalChartedSpace
    letI : ChartedSpace SpaceModel Q := P.actualSamePhysicalChartedSpace
    IsManifold CutModel ∞ B → IsManifold CutModel ∞ Q →
    (∀i,ContMDiffOn CutModel RModel ∞ (L i) (C i).U) →
    (∀i,∃ T V Grad Emax Zmax Rmax : ℝ,0≤V ∧
      (∀r≥T,P.volume {q|q∈(C i).U ∧ L i q∈Icc r (r+1)}≤ENNReal.ofReal V) ∧
      ∀q∈(C i).U,T≤L i q→
        let w := Fq.nativeScalarGradient q (L i ∘ (P.chart q).symm) (P.chart q q)
        SpinClifford.dot w w≤Grad ∧ |E.pairing (L i) q|≤Emax ∧ |Z.pairing (L i) q|≤Zmax ∧
          |actualNativeFullScalarCurvature (P.metric q) (P.chart q q)|≤Rmax) →
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e P hp hm E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e P hp hm Z
    ∃ D : ActualSpinEndHeightCover B (Bool×I),
      (∀k,D.tail k=(actualSpinTrueOpenTailAbovePhysicalHeight (G k) (d k.2):Set B)) ∧
      (∀k,D.depth k=actualSpinNativeSmoothCutHeightProfile (d k.2) ∘ actualSpinRawOriginalCollarClock (G k)) ∧
      (∀x,D.height (ρ x)=D.height x) ∧
      (∀k,∃(reflected : Bool) (j : Bool×I) (T : ℝ),∀x∈D.tail k,T≤D.depth k x→
        (if reflected then ρ else Homeomorph.refl B) x∈U∩D.tail j) ∧
      ∃ V≥0,(∀ (k : Bool×I) (n : ℕ),2≤n→
        (@ActualSpatialMetricAtlas.volume B inferInstance mB boB nB scB A)
          {x : B|x∈U ∧ x∈D.tail k ∧ D.height x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal V) ∧
        (∀k,∃ T C : ℝ,∀x∈U∩D.tail k,T≤D.height x→
          |actualNativeFullScalarCurvature (A.metric x) (A.chart x x)|≤C) ∧
        (∀k,∃ T G : ℝ,∀x∈U∩D.tail k,T≤D.height x→F.physicalScalarGradientLength D.height x≤G) ∧
        (∀k,∃ G≥0,∀ᶠ x in D.markedEndFilter k,∀h:x∈U,
          |E'.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤G ∧
          |Z'.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤G) := by
  classical
  intro L G
  letI : ChartedSpace SpaceModel B := A.actualSamePhysicalChartedSpace
  letI : ChartedSpace SpaceModel Q := P.actualSamePhysicalChartedSpace
  intro HB HQ raw prices E' Z'
  let ε : I→ℝ := fun _=>1/2
  have ep (i : I) : 0<ε i := by norm_num [ε]
  let e₀ := (actualSeamlessOriginalBaseProjection : (b ⁻¹' Ioi (0:ℝ) : Set Q)≃ₜ Q)
  have away (i : I) (q : Q) (_ : q∈(C i).U) : ε i≤b (e₀.symm q).val := by
    change (1:ℝ)/2≤1
    norm_num
  have bn (q : Q) : 0≤b q := zero_le_one
  have bc : Continuous b := continuous_const
  have cut : IsCompact (originalDistinctAngularEndCut
      (fun i=>actualSpinOldOrbitCollarOnTheSameFilledOpenHalf bc e₀ (C i) (ε i) (ep i) (away i))
      d (Finset.univ : Finset I)) := by
    have E := the_true_seamless_original_base_uses_the_identical_compact_cut_without_an_extra_core_input C d
    exact E.symm ▸ core
  exact the_same_actual_logarithmic_roster_produces_one_whole_measured_dirac_height_and_all_its_labelled_prices_from_the_original_open_half_alone
    bc bn e₀ A P C d deep dp ε ep away sep F Fq E Z cut HB HQ hp hm hn frame raw prices

#print axioms the_same_seamless_measured_physical_atlas_receives_one_dirac_exhaustion_from_its_literal_original_roster
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
