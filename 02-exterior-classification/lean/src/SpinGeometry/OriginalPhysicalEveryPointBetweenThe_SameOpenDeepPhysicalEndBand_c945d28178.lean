import C30RSeatSpin.OriginalPhysicalEveryLateOldPositivePageRetainsOnlyTheSameFixedLogarithmicFrontierLayersR2
import C30RTod5LiteralFillingReflectionInItsOwnPhysicalChartsR4

/-! In the actual double, every point between the two fixed real
comparison cuts has a genuine sufficiently deep original end label.
The earlier physical temporal thresholds are strict on one common
open buffer, and remain so through the literal join. -/
namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The time-clock price which holds on the actual marked deep ends
can be used throughout the complementary filled bands. The label is
the projection of this very point of the signed double, including
a point on the artificial zero join. -/
theorem c30rTod2_the_real_band_between_the_same_two_comparison_cores_lies_in_one_open_buffer_of_its_actual_deep_physical_end_labels
    {Q I : Type*} [TopologicalSpace Q] [Fintype I]
    {Y : I→Type*} [∀ i,TopologicalSpace (Y i)] {S : Set Q} (d : S→ℝ)
    [T2Space (ActualFillingDouble d)]
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i)) (m c : I→ℝ)
    (heads : ∀ i,m i<c i)
    (high : ∀ i,IsClosed {q : Q|q∈(e i).source ∧ c i≤(e i q).1})
    (compact : IsCompact (c30rTod5SameOriginalCut e c))
    (P : OpenPartialHomeomorph Q (ActualFillingDouble d))
    (keep : c30rTod5SameOriginalCut e c⊆P.source)
    (old : P.source⊆S)
    (read : ∀ q (Q₀ : q∈P.source),P q=actualFillingDoubleIncl d true ⟨q,old Q₀⟩) :
    let X := ActualFillingDouble d
    let ρ := actualFillingDoubleReflect d
    let K := P '' c30rTod5SameOriginalCut e c
    let K' := ρ '' K
    let Band := (interior K ∪ interior K')ᶜ
    let q : X→Q := fun x=>x.val.2.val
    let V : Set X := ⋃ i,q ⁻¹' ((e i).source ∩ (e i) ⁻¹' (Ioi (m i)×ˢ(univ:Set (Y i))))
    IsOpen V ∧ Band⊆V ∧ ∀ x∈V,∃ i,q x∈(e i).source ∧ m i<(e i (q x)).1 := by
  intro X ρ K K' Band q V
  have qc : Continuous q :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have Wo (i : I) :
      IsOpen ((e i).source ∩ (e i) ⁻¹' (Ioi (m i)×ˢ(univ:Set (Y i)))) :=
    (e i).continuousOn.isOpen_inter_preimage (e i).open_source (isOpen_Ioi.prod isOpen_univ)
  have Vo : IsOpen V := isOpen_iUnion (fun i=>(Wo i).preimage qc)
  obtain ⟨_,inter,_⟩ :=
    c30rTod5_the_actual_retained_positive_page_has_no_comparison_frontier_except_its_own_original_fixed_logarithmic_layers
      e c high P compact keep
  have ρC : Continuous ρ := (actualFillingDouble_reflection_is_continuous_involution d).1
  have ρinv : Involutive ρ := (actualFillingDouble_reflection_is_continuous_involution d).2
  have ρopen : IsOpen (ρ '' interior K) := by
    have eq : ρ '' interior K=ρ ⁻¹' interior K := by
      ext x
      constructor
      · rintro ⟨y,Y,rfl⟩
        change ρ (ρ y)∈interior K
        rw [ρinv y]
        exact Y
      · intro X
        exact ⟨ρ x,X,ρinv x⟩
    rw [eq]
    exact isOpen_interior.preimage ρC
  have ρint : ρ '' interior K⊆interior K' :=
    interior_maximal (image_mono interior_subset) ρopen
  refine ⟨Vo,?_,?_⟩
  · intro x Xb
    have deeper : ∃ i,q x∈(e i).source ∧ c i≤(e i (q x)).1 := by
      by_contra no
      have shallower (i : I) (S₀ : q x∈(e i).source) : (e i (q x)).1<c i :=
        lt_of_not_ge (fun deep=>no ⟨i,S₀,deep⟩)
      have qK : q x∈c30rTod5SameOriginalCut e c := by
        intro deep
        obtain ⟨i,S₀,D⟩ := mem_iUnion.mp deep
        exact (not_lt_of_ge (shallower i S₀).le) D
      have xI : P (q x)∈interior K := inter (q x) shallower
      have lit : P (q x)=actualFillingDoubleIncl d true x.val.2 := by
        exact read (q x) (keep qK)
      obtain ⟨⟨b,p⟩,E⟩ := x.property
      have xp : actualFillingDoubleIncl d b p=x := Subtype.ext E
      have eq : p=x.val.2 := congrArg (fun z : X=>z.val.2) xp
      have isPage : actualFillingDoubleIncl d b x.val.2=x := eq ▸ xp
      cases b
      · have neg : ρ (P (q x))=x := by
          rw [lit]
          exact (actualFillingDouble_reflection_reads_same_incl d true x.val.2).trans isPage
        have x' : x∈interior K' := ρint ⟨P (q x),xI,neg⟩
        exact Xb (Or.inr x')
      · exact Xb (Or.inl ((lit.trans isPage) ▸ xI))
    obtain ⟨i,S₀,D⟩ := deeper
    exact mem_iUnion.mpr ⟨i,S₀,(heads i).trans_le D,mem_univ _⟩
  · intro x X₀
    obtain ⟨i,H⟩ := mem_iUnion.mp X₀
    exact ⟨i,H.1,H.2.1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_real_band_between_the_same_two_comparison_cores_lies_in_one_open_buffer_of_its_actual_deep_physical_end_labels

