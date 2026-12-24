import TOD4_TOD5_S1_ACTUAL_ONE_SELECTED_FIRST_CLOCK_KEEPS_THE_EXACT_LABELLED_EXTERIOR_AND_THE_GENUINE_LONG_AND_SHORT_TUBES_R2
import TOD6_OTHER_END_ACTUAL_BOTH_GENUINE_ORDINARY_HORIZON_EXCLUSIONS_FOR_THE_SAME_SELECTED_LABELLED_CUT_AND_ORIGINAL_PHYSICAL_METRIC_DISCHARGE_THE_SECTION_FOUR_COMPACT_WIDENING_INTERFACE_R7
import TOD6_OTHER_END_ACTUAL_ORIGINAL_CO_FINAL_CORE_EQUIV_EXACT_COVER
import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_ORIGINAL_RADIAL_TRUNCATION_BUILDS_ITS_TRUE_HAUSDORFF_WEAK_GRAPH_BASE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 4000000 in
/-- C30R's actual marked compact end decomposition constructs
the first temporal atlas on every sufficiently far truncation
of the same retained old cut. Both ordinary no-imprisonment
branches are consequences of the original H and chosen cut,
not premises. This keeps the real copied open exterior, the
global compact cone cap, the longer tube and its shorter
quotients on precisely the same source. -/
theorem ClassificationInput.actualS1_c30r_original_marked_end_decomposition_constructs_the_real_first_clock_open_labelled_exterior_and_true_long_and_short_verticals
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior)
    (original : ∃ (c : Fin H.endCount→ℝ) (K : Set M),IsCompact K∧
      (∀ i,(H.finiteEnds i).R₀<c i)∧
      closure (range H.cut.inclusion)=K∪⋃ i,endTail (H.finiteEnds i).ι (c i)∧
      Disjoint K (⋃ i,endTail (H.finiteEnds i).ι (c i))) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let S₀ := H.otherEndActualSeparatedOriginalCut x₀.val
    ∃ R₀>H.R,∀ R≥R₀,
      let C := H.actualS1SelectedTruncatedOldClosure x₀ R
      IsCompact C∧C⊆closure S₀∧(closure S₀ \ S₀)⊆C∧
      ∃ (K : Set L) (f : K→M) (Q D₀ : Set M) (π : M→M) (V : (x : M)→TVec x),
        let G := f '' (Subtype.val ⁻¹' C)
        let D : Set Q := Subtype.val ⁻¹' G
        IsClosedEmbedding f∧C⊆interior K∧range f⊆H.outside∧
        IsOpen Q∧G⊆Q∧ContMDiffOn STModel STModel ∞ π Q∧
        IsOpen D₀ ∧ D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩{x : L|x.point∈H.outside})) ∧
        MapsTo π D₀ H.outside ∧
        (∀ x : K,f x∈Q→π (f x)=x.val.point) ∧
        (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z) ∧
        (∀ x∈Q,FutureTimelike H.g H.timeDirection (π x) (V (π x))) ∧
        Nonempty (ActualS1FirstThickeningPhysicalWidth H Q π V) ∧
        ∃ (τ : Q→ℝ) (J : Finset D) (A : D→OpenPartialHomeomorph Q M) (p : D→M) (W : D→Set Q),
          D⊆⋃ i∈J,W i ∧ (∀ i∈J,IsOpen (W i)∧W i⊆(A i).source∧
            EqOn (π∘(Subtype.val : Q→M)) (A i) (A i).source∧
            MapsTo (π∘(Subtype.val : Q→M)) (W i) (extChartAt STModel (p i)).source)∧
          (∀ i∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(A i).symm) ((A i) '' W i)) ∧
          (∀ i∈J,∀ x∈W i,∀ u : SpaceTimeModel,
            let e := extChartAt STModel (p i)
            let z := e (π x.val)
            let g := H.actualS1AuxiliaryWrittenMetric V (p i)
            let g₁ := coordTensor H.g (p i)
            chartB g z u u=1→chartB g₁ z u u≤0→chartB g₁ z u (writtenTime V (p i) z)≤0 →
            (1/2:ℝ)≤fderiv ℝ (τ∘(A i).symm∘e.symm) z u) ∧
          ∃ (B : Set Q) (b : ℝ) (Φ : Q×ℝ→Q),
            IsOpen B ∧ D⊆B ∧ 0<b ∧ ContinuousOn Φ (B×ˢIcc (-b) b) ∧
            (∀ x∈B,Φ (x,0)=x) ∧ ActualS1RestartVerticalGerm B b Φ ∧
            (∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom (π∘Subtype.val) τ V,
              ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t) ∧
            (∀ x∈B,∀ t∈Icc (-b) b,τ (Φ (x,t))=τ x+t ∧
              (t<0→Chronological H.g H.timeDirection (π (Φ (x,t)).val) (π x.val))∧
              (0<t→Chronological H.g H.timeDirection (π x.val) (π (Φ (x,t)).val))) ∧
            ∀ δ>0,∃ (U : Set Q) (r : ℝ) (DU : D⊆U),
          let φ := fun p : ℝ×Q=>Φ (p.2,p.1)
          ∃ A : ActualS1ShortLocalFlowData U φ r,
            let R := actualS1ShortLocalFlowSetoid U φ r A
            let p : U→Quotient R := Quotient.mk R
            IsOpen U∧IsOpenQuotientMap p∧T2Space (Quotient R)∧
            Topology.IsClosedEmbedding (fun x : D=>p ⟨x.val,DU x.property⟩) ∧
            U⊆B ∧ 0<r ∧ r≤δ ∧ 3*r≤b ∧ ContinuousOn Φ (U×ˢIcc (-r) r) ∧
            (∀ x∈U,∃ N : ActualS1PhysicalTemporalNativeRoom (π∘Subtype.val) τ V,
              ∀ t∈Icc (-r) r,N.readsArc (fun s=>Φ (x,s)) t) ∧
            ∀ x∈U,∀ t∈Icc (-r) r,τ (Φ (x,t))=τ x+t := by
  intro L S₀
  have core := H.original_marked_cofinal_core_iff_exact_disjoint_cover.mpr original
  obtain ⟨R₀,hR₀,hR⟩ := H.actualS1_true_far_truncations_retain_the_same_labelled_old_cut_closure_off_the_closed_tail core x₀
  refine ⟨R₀,hR₀,?_⟩
  intro R RR C
  obtain ⟨CC,CS,_,LU,E⟩ := hR R RR
  have LC : (closure S₀ \ S₀)⊆C := by
    intro l X
    have Y : l∈closure S₀∩_ := ⟨X.1,LU X⟩
    rw [E] at Y
    exact Y.1
  refine ⟨CC,CS,LC,?_⟩
  have EC : IsCompact ((fun x : L=>x.point) '' C) := CC.image OriginalExteriorSideGerm.point_continuous
  exact H.actualS1_original_selected_first_clock_keeps_its_real_labelled_DOC_and_its_one_larger_tube_with_every_short_quotient
    x₀ C CC CS (fun V VS VT=>
      H.other_end_actual_original_stationary_marked_cut_supplies_both_true_ordinary_horizon_exclusions_on_the_same_selected_label_projection
        x₀ V _ EC VS (fun x X=>(VT x X).1))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_c30r_original_marked_end_decomposition_constructs_the_real_first_clock_open_labelled_exterior_and_true_long_and_short_verticals
