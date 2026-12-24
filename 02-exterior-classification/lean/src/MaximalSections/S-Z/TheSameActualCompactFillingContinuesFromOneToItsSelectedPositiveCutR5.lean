import C30RTod5TheSameFixedFilledLimitCarriesItsOwnNonnegativeContactOnTheWholeComparisonCoreR8
import C30RTod5TheOriginalComparisonCoreClosesContactOnItsOwnFilledChartsAndGenuineRimLapsesR3

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology BoundedContinuousFunction ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- Exact positive-parameter continuation on one and the same
physical filling. Its seed is the genuine original maximum at 1.
Openness is for the unprojected equation and the actual comparison
gap including at the endpoint. The limit takes one uniform HEIGHT
subsequence and genuinely returned native first-jet germs, and
proves the nonnegative physical contact comparison without a
globally prescribed derivative limit. On the real frontier use
only the same graph's original model-lapse tolerances. Inside,
Maxwell and Raychaudhuri act in each true unchanged room. -/
theorem c30rTod5_one_actual_fixed_physical_filling_continues_its_real_maximal_solutions_from_one_to_the_chosen_positive_parameter_cut
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (F : C30RTod5ActualSameFillingSharpFamily A) (L : ℝ→B→ℝ)
    (δ η : ℝ) (δ₀ : 0<δ) (δ₁ : δ<1) (η₀ : 0≤η) (small : 2*η+η^2<δ*(1+δ)^3/4)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (Lor : ∀ t∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (F.G t p y) a b=graphMinkowskiPair (J a) (J b))
    (K V : Set B) (Kc : IsCompact K) (Kn : IsConnected K) (rim : (frontier K).Nonempty)
    (Vo : IsOpen V) (KV : K⊆V)
    (Lc : ContinuousOn (fun z : ℝ×B=>L z.1 z.2) (Icc δ (1:ℝ)×ˢV))
    (Lp : ∀ t∈Icc δ (1:ℝ),∀ x∈K,0<L t x)
    (physical : ∀ t∈Icc δ (1:ℝ),∀ x∈K,C30RTod5TrueUnchangedComparisonRoom D Q F L t x)
    (x₀ : B) (u₁ : B→ᵇℝ) (seed : C30RTod5ActualNormalizedSharpZero F x₀ 1 u₁)
    (sphere : ∀ t∈Icc δ (1:ℝ),∀ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ t u→
      ∀ x∈frontier K,
        let P := actualFillingCenteredNativePressure A (F.nativeSharp t) 0 x (u∘(A.chart x).symm)
        let N_b := (L t x)^((1:ℝ)/3)/Real.sqrt P
        |N_b-(1+t)/2|≤η ∨ |N_b|≤η)
    (compactLimits : ∀ (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ)) (u : ℕ→B→ᵇℝ),
      s.val<1→Tendsto t atTop (𝓝 s) →
      (∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n) ∧
        ∀ x∈K,0<c30rTod5NativeSharpContactGap F L (t n).val (u n) x) →
      ∃ (w : B→ᵇℝ) (d : ℕ→ℕ),StrictMono d ∧ Tendsto (u∘d) atTop (𝓝 w) ∧
        ∀ p y,y∈(A.chart p).target→
          Nonempty (C30RTod5FilledSharpPhysicalLimitJetGerm A (F.nativeSharp s.val) (u∘d) p y)) :
    ∀ s∈Icc δ (1:ℝ),∃ v,C30RTod5ActualNormalizedSharpZero F x₀ s v ∧
      ∀ x∈K,0<c30rTod5NativeSharpContactGap F L s v x := by
  classical
  let P := Icc δ (1:ℝ)
  let E : Set P := {s|∃ u,C30RTod5ActualNormalizedSharpZero F x₀ s.val u ∧
    ∀ x∈K,0<c30rTod5NativeSharpContactGap F L s.val u x}
  have E1 : (⟨1,δ₁.le,le_rfl⟩:P)∈E := by
    refine ⟨u₁,seed,?_⟩
    intro x _
    unfold c30rTod5NativeSharpContactGap
    norm_num
  have Eo : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro s Es
    obtain ⟨u,Z,G⟩ := Es
    exact c30rTod5_the_same_closed_parameter_filling_has_its_true_relative_open_positive_gap_branch
      A F L he hq δ δ₀ δ₁ joint Lor x₀ K V Kc Vo KV Lc Lp s u Z G
  have Lc' (x : B) (X : x∈K) : Continuous (fun z : P=>L z.val x) :=
    continuousOn_univ.mp (Lc.comp (continuous_subtype_val.prodMk continuous_const).continuousOn
      (fun z _=>⟨z.property,KV X⟩))
  have Ec : IsClosed E := by
    apply isClosed_of_closure_subset
    intro s Es
    by_cases one : s.val=1
    · have eq : s=(⟨1,δ₁.le,le_rfl⟩:P) := Subtype.ext one
      exact eq.symm ▸ E1
    obtain ⟨t,T,tL⟩ := mem_closure_iff_seq_limit.mp Es
    have tE (n : ℕ) : ∃ u,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val u ∧
        ∀ x∈K,0<c30rTod5NativeSharpContactGap F L (t n).val u x := T n
    choose u U using tE
    obtain ⟨w,d,dm,wL,rooms⟩ := compactLimits s t u (lt_of_le_of_ne s.property.2 one) tL U
    obtain ⟨Z,G⟩ :=
      c30rTod5_the_same_filled_uniform_limit_inherits_its_nonnegative_actual_comparison
        A F L P s (t∘d) (tL.comp dm.tendsto_atTop) (u∘d) w wL x₀
        (fun n=>(U (d n)).1.2.1) hq rooms joint K Lc' (Lp s.val s.property)
        (fun n x X=>((U (d n)).2 x X).le)
    have smooth (p : B) :
        ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target :=
      contMDiffOn_iff_contDiffOn.mp (Z.1.comp_contMDiffOn (he p))
    obtain ⟨C,bd,zeroGerm⟩ :=
      c30rTod5_the_actual_unchanged_rooms_and_same_rim_lapses_discharge_the_contact_at_parameter_limit
        D Q F L w δ s.val η δ₀ s.property η₀ small smooth Z.2.2.1 Z.2.2.2 K Kc.isClosed
        (physical s.val s.property) (sphere s.val s.property w Z) G
    exact ⟨w,Z,c30rTod5_positive_actual_comparison_boundary_and_interior_zero_germs_exclude_all_contact
      K Kc.isClosed Kn rim _ C G bd zeroGerm⟩
  letI : PreconnectedSpace P := Subtype.preconnectedSpace isPreconnected_Icc
  have all : E=univ := (show IsClopen E from ⟨Ec,Eo⟩).eq_univ ⟨_,E1⟩
  intro s T
  have actual : (⟨s,T⟩:P)∈E := all.symm ▸ mem_univ _
  exact actual

#print axioms c30rTod5_one_actual_fixed_physical_filling_continues_its_real_maximal_solutions_from_one_to_the_chosen_positive_parameter_cut
end
end EMClassification.Tod4
