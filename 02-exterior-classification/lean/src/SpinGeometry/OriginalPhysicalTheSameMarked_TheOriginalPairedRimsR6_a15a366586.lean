import C30RSeatSpin.OriginalPhysicalTheSameActualCutOnTheTrueRetainedPageHasExactlyItsPhysicalComparisonSpheresR2
import C30RTod5LiteralFillingReflectionInItsOwnPhysicalChartsR4

/-! The two unchanged physical cores of the fixed filled double have
one and the same marked cutoff. The intervening closed piece is an
actual subset of that double, and its only frontier is the two copies
of the true comparison spheres. Their fixed annular buffers therefore
suffice to complete the interior cover used for compactness. -/
namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

private theorem same_marked_cut_closure_interior
    {Q X I : Type*} [TopologicalSpace Q] [TopologicalSpace X] [T2Space X]
    [Fintype I] {Y : I→Type*} [∀ i,TopologicalSpace (Y i)]
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i)) (c : I→ℝ) {φ : I→ℝ→ℝ}
    (C : C30RTod5SamePhysicalCutRadius e c φ)
    (high : ∀ i,IsClosed {q : Q|q∈(e i).source ∧ c i≤(e i q).1})
    (sep : Pairwise (Disjoint on (fun i=>(e i).source)))
    (P : OpenPartialHomeomorph Q X) (keep : c30rTod5SameOriginalCut e c⊆P.source) :
    closure (interior (P '' c30rTod5SameOriginalCut e c))=P '' c30rTod5SameOriginalCut e c := by
  let K := P '' c30rTod5SameOriginalCut e c
  obtain ⟨Kc,strict,old⟩ :=
    c30rTod5_the_actual_retained_positive_page_has_no_comparison_frontier_except_its_own_original_fixed_logarithmic_layers
      e c high P C.compactCut keep
  change closure (interior K)=K
  refine le_antisymm (closure_minimal interior_subset Kc.isClosed) ?_
  intro x xK
  by_cases xI : x∈interior K
  · exact subset_closure xI
  have fx : x∈frontier K := ⟨subset_closure xK,xI⟩
  obtain ⟨i,y,Yt,qK,hxy⟩ := old x fx
  subst x
  let q := (e i).symm (c i,y)
  let g (a : ℝ) : ℝ×Y i := (c i-a,y)
  let f : ℝ→Q := (e i).symm ∘ g
  have cG : Continuous g := (continuous_const.sub continuous_id).prodMk continuous_const
  have g₀ : g 0=(c i,y) := by simp [g]
  have f₀ : f 0=q := congrArg (fun u : ℝ×Y i=>(e i).symm u) g₀
  have cF : ContinuousAt f 0 :=
    ((e i).continuousOn_symm.continuousAt ((e i).open_target.mem_nhds (g₀.symm ▸ Yt))).comp cG.continuousAt
  have cP : ContinuousAt (P ∘ f) 0 :=
    (P.continuousOn.continuousAt (P.open_source.mem_nhds (f₀.symm ▸ keep qK))).comp cF
  apply _root_.mem_closure_iff.mpr
  intro U Uo Ux
  have at₀ : (P∘f) 0∈U := by
    change P (f 0)∈U
    rw [f₀]
    exact Ux
  have near : ∀ᶠ a : ℝ in 𝓝 0,g a∈(e i).target ∧ (P∘f) a∈U :=
    (cG.continuousAt.tendsto.eventually ((e i).open_target.mem_nhds (g₀.symm ▸ Yt))).and
      (cP.tendsto.eventually (Uo.mem_nhds at₀))
  obtain ⟨δ,d,B⟩ := Metric.mem_nhds_iff.mp near
  have ap : 0<δ/2 := by linarith only [d]
  have aB : δ/2∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ap]
    linarith only [d]
  obtain ⟨V,W⟩ := B aB
  refine ⟨(P∘f) (δ/2),W,strict (f (δ/2)) ?_⟩
  intro j js
  have si : f (δ/2)∈(e i).source := (e i).map_target V
  have ji : j=i := by
    by_contra n
    exact Set.disjoint_left.mp (sep n) js si
  subst j
  change (e i ((e i).symm (g (δ/2)))).1<c i
  rw [(e i).right_inv V]
  change c i-δ/2<c i
  linarith only [ap]

/-- No separate filled band or new boundary is chosen. Both copy
frontiers are exact, and every point off the displayed original
sphere buffers belongs to one of the three genuine open interiors. -/
theorem c30rTod2_the_literal_reflection_of_the_same_original_comparison_cut_has_one_compact_join_with_exactly_its_two_physical_marked_rims
    {Q I : Type*} [TopologicalSpace Q] [Fintype I]
    {Y : I→Type*} [∀ i,TopologicalSpace (Y i)] {S : Set Q} (d : S→ℝ)
    [T2Space (ActualFillingDouble d)] [CompactSpace (ActualFillingDouble d)]
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i)) (c : I→ℝ) {φ : I→ℝ→ℝ}
    (C : C30RTod5SamePhysicalCutRadius e c φ)
    (high : ∀ i,IsClosed {q : Q|q∈(e i).source ∧ c i≤(e i q).1})
    (sep : Pairwise (Disjoint on (fun i=>(e i).source)))
    (P : OpenPartialHomeomorph Q (ActualFillingDouble d))
    (keep : c30rTod5SameOriginalCut e c⊆P.source)
    (page : ∀ q∈P.source,0<(P q).val.1) :
    let X := ActualFillingDouble d
    let ρ := actualFillingDoubleReflect d
    let K := P '' c30rTod5SameOriginalCut e c
    let K' := ρ '' K
    let Band := (interior K ∪ interior K')ᶜ
    let Rim := ⋃ i,(fun y : Y i=>P ((e i).symm (c i,y))) '' {y | (c i,y)∈(e i).target}
    IsCompact K ∧ IsCompact K' ∧ Disjoint K K' ∧
      IsCompact Band ∧ frontier K=Rim ∧ frontier K'=ρ '' Rim ∧
      frontier Band=Rim ∪ ρ '' Rim ∧
      ∀ U : Set X,Rim ∪ ρ '' Rim⊆U →
        ∀ x : X,x∈interior K ∨ x∈interior K' ∨ x∈interior Band ∨ x∈U := by
  intro X ρ K K' Band Rim
  have ρdata := actualFillingDouble_reflection_is_continuous_involution d
  have ρC : Continuous ρ := ρdata.1
  have hcInvol : Involutive ρ := ρdata.2
  obtain ⟨Kc,_,_,edge⟩ :=
    c30rTod2_the_same_original_cut_in_its_real_positive_page_is_connected_and_has_exactly_the_true_comparison_spheres_as_its_frontier
      e c C high sep P keep
  change frontier K=Rim at edge
  have Rclosed : closure (interior K)=K := same_marked_cut_closure_interior e c C high sep P keep
  have K'c : IsCompact K' := Kc.image ρC
  have both : Disjoint K K' := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨q,qK,rfl⟩ ⟨z,⟨v,vK,rfl⟩,eq⟩
    have a := page q (keep qK)
    have b := page v (keep vK)
    have f := congrArg (fun p : X=>p.val.1) eq
    change -(P v).val.1=(P q).val.1 at f
    linarith only [a,b,f]
  have rImg (U : Set X) : ρ '' U=ρ ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,Y,rfl⟩
      change ρ (ρ y)∈U
      rw [hcInvol y]
      exact Y
    · intro Y
      exact ⟨ρ x,Y,hcInvol x⟩
  have rInt : interior K'=ρ '' interior K := by
    apply le_antisymm
    · intro x X'
      have pre : ρ ⁻¹' interior K'⊆K := by
        intro z Z
        have M : ρ z∈K' := interior_subset Z
        obtain ⟨y,Y,E⟩ := M
        have yz : y=z := (hcInvol y).symm.trans ((congrArg ρ E).trans (hcInvol z))
        exact yz ▸ Y
      have rO := interior_maximal pre (isOpen_interior.preimage ρC)
      refine ⟨ρ x,rO ?_,hcInvol x⟩
      change ρ (ρ x)∈interior K'
      rw [hcInvol x]
      exact X'
    · apply interior_maximal (image_mono interior_subset)
      rw [rImg]
      exact isOpen_interior.preimage ρC
  have R'closed : closure (interior K')=K' := by
    refine le_antisymm (closure_minimal interior_subset K'c.isClosed) ?_
    rintro _ ⟨y,Y,rfl⟩
    have Y' : y∈closure (interior K) := by rw [Rclosed]; exact Y
    apply _root_.mem_closure_iff.mpr
    intro U Uo Uy
    obtain ⟨z,zU,zK⟩ := _root_.mem_closure_iff.mp Y' (ρ ⁻¹' U) (Uo.preimage ρC) Uy
    refine ⟨ρ z,zU,?_⟩
    rw [rInt]
    exact ⟨z,zK,rfl⟩
  have closeK : closure K=K := Kc.isClosed.closure_eq
  have closeK' : closure K'=K' := K'c.isClosed.closure_eq
  have edge' : frontier K'=ρ '' Rim := by
    rw [←edge,rImg]
    ext x
    have xi : x∈interior K' ↔ ρ x∈interior K := by simp only [rInt,rImg,mem_preimage]
    have xk : x∈K' ↔ ρ x∈K := by
      change x∈ρ '' K ↔ _
      simp only [rImg,mem_preimage]
    change x∈frontier K' ↔ ρ x∈frontier K
    simp only [frontier,closeK',closeK,Set.mem_sdiff,xi,xk]
  have bc : IsClosed Band := (isOpen_interior.union isOpen_interior).isClosed_compl
  have cl : closure (interior K ∪ interior K')=K∪K' := by rw [closure_union,Rclosed,R'closed]
  have bEdge : frontier Band=frontier K ∪ frontier K' := by
    ext x
    have ib : interior Band=(K∪K')ᶜ := by
      change interior ((interior K ∪ interior K')ᶜ)=(K∪K')ᶜ
      rw [interior_compl,cl]
    unfold frontier
    rw [bc.closure_eq,ib,closeK,closeK']
    change (x∉interior K ∪ interior K' ∧ x∉(K∪K')ᶜ) ↔
      x∈(K \ interior K) ∪ (K' \ interior K')
    simp only [mem_compl_iff,not_not,mem_union,Set.mem_sdiff]
    constructor
    · rintro ⟨no, h|h⟩
      · exact Or.inl ⟨h,fun hn=>no (Or.inl hn)⟩
      · exact Or.inr ⟨h,fun hn=>no (Or.inr hn)⟩
    · rintro (⟨h,hi⟩|⟨h,hi⟩)
      · exact ⟨fun h' => h'.elim hi (fun hn=>Set.disjoint_left.mp both h (interior_subset hn)),Or.inl h⟩
      · exact ⟨fun h' => h'.elim (fun hn=>Set.disjoint_left.mp both (interior_subset hn) h) hi,Or.inr h⟩
  rw [edge,edge'] at bEdge
  refine ⟨Kc,K'c,both,bc.isCompact,edge,edge',bEdge,?_⟩
  intro U sub x
  by_cases a : x∈interior K
  · exact Or.inl a
  by_cases b : x∈interior K'
  · exact Or.inr (Or.inl b)
  by_cases t : x∈interior Band
  · exact Or.inr (Or.inr (Or.inl t))
  have Bx : x∈Band := fun h=>h.elim a b
  exact Or.inr (Or.inr (Or.inr (sub (bEdge ▸ (show x∈frontier Band from ⟨subset_closure Bx,t⟩)))))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_literal_reflection_of_the_same_original_comparison_cut_has_one_compact_join_with_exactly_its_two_physical_marked_rims

