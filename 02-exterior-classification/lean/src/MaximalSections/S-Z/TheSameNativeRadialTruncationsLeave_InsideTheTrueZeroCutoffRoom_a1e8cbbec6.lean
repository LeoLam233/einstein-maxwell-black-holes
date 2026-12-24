import C30RTod5TrueExhaustionCoreR2

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The depth at the head of the physical switch and the depth of
the final seam are separate. The same genuine normalized radial gap
has value one throughout an original OPEN neighborhood of every fixed
compact for all distant truncations. We use the actual disjoint end
products, their closed deep tails, and their original compact remainder.
In particular a point merely retained before the seam is not mistaken
for a point still in the unchanged original metric. -/
theorem c30rTod5_the_same_cofinal_real_truncations_have_an_unchanged_open_room_about_every_fixed_original_compact
    {Q I : Type*} [TopologicalSpace Q] [PreconnectedSpace Q] [Finite I]
    {Y : I→Type*} [∀ i,TopologicalSpace (Y i)] [∀ i,CompactSpace (Y i)]
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i))
    (a b₀ : I→ℝ) (ab₀ : ∀ i,a i<b₀ i)
    (target : ∀ i,(e i).target=Ioi (a i)×ˢ(univ : Set (Y i)))
    (disj : Pairwise (Disjoint on (fun i=>(e i).source)))
    (closed : ∀ i,IsClosed {x:Q|x∈(e i).source∧b₀ i≤(e i x).1})
    (old : Set Q) (oldC : IsCompact old)
    (cover : ∀ x,x∈old ∨ ∃ i,x∈(e i).source∧b₀ i≤(e i x).1)
    (b c : ℕ→I→ℝ) (head : ∀ n i,b₀ i≤b n i) (rim : ∀ n i,b n i<c n i)
    (headInf : ∀ i,Tendsto (fun n=>b n i) atTop atTop)
    (φ : ℕ→I→ℝ→ℝ) (φC : ∀ n i,Continuous (φ n i)) (φA : ∀ n i,StrictAnti (φ n i))
    (φhead : ∀ n i,φ n i (b n i)=1) (φrim : ∀ n i,φ n i (c n i)=0)
    (i₀ : I) (y₀ : Y i₀) :
    let K (n : ℕ) := (⋃ i,{x:Q|x∈(e i).source∧c n i<(e i x).1})ᶜ
    let W (n : ℕ) := (⋃ i,{x:Q|x∈(e i).source∧b n i≤(e i x).1})ᶜ
    ∃ d : ℕ→Q→ℝ,
      (∀ n,IsCompact (K n) ∧ IsConnected (K n) ∧ Continuous (d n) ∧
        IsOpen (W n) ∧ W n⊆K n ∧
        (∀ x,0≤d n x ∧ d n x≤1) ∧
        (∀ i x,x∈(e i).source→d n x=min 1 (max 0 (φ n i ((e i x).1)))) ∧
        (∀ x∈K n,d n x=0↔∃ i,x∈(e i).source∧(e i x).1=c n i) ∧
        (∀ x∈W n,d n x=1) ∧ ∃ x : K n,d n x.val=0) ∧
      (∀ C : Set Q,IsCompact C→∀ᶠ n in atTop,
        ∃ V : Set Q,IsOpen V ∧ C⊆V ∧ ∀ x∈V,x∈K n ∧ d n x=1) := by
  classical
  intro K W
  let A (n : ℕ) (i : I) : Set Q := {x:Q|x∈(e i).source∧b n i≤(e i x).1}
  let gap (n : ℕ) (i : I) (x : Q) := min 1 (max 0 (φ n i ((e i x).1)))
  let d (n : ℕ) (x : Q) : ℝ := if J : ∃ i,x∈A n i then gap n (Classical.choose J) x else 1
  have ai (n : ℕ) (i : I) : A n i⊆(e i).source := fun _ P=>P.1
  have ex := c30rTod5_true_individual_radial_thresholds_exhaust_all_original_compacts_in_open_rooms
    e b₀ closed b head headInf
  have Wopen (n : ℕ) : IsOpen (W n) := (ex.1 n).1
  have WK (n : ℕ) : W n⊆K n := by
    intro x X N
    obtain ⟨i,E,L⟩ := mem_iUnion.mp N
    exact X (mem_iUnion.mpr ⟨i,E,(rim n i).le.trans L.le⟩)
  have coreOne (n : ℕ) (x : Q) (X : x∈W n) : d n x=1 :=
    dite_eq_right (fun ⟨i,A⟩=>X (mem_iUnion.mpr ⟨i,A⟩))
  have ownGap (n : ℕ) (i : I) (x : Q) (X : x∈(e i).source) : d n x=gap n i x := by
    by_cases J : ∃ j,x∈A n j
    · have which : Classical.choose J=i := by
        by_contra N
        exact Set.disjoint_left.mp (disj N) (ai _ _ (Classical.choose_spec J)) X
      rw [show d n x=gap n (Classical.choose J) x from dite_eq_left J,which]
    · have out : (e i x).1<b n i := lt_of_not_ge (fun v=>J ⟨i,X,v⟩)
      have wide : 1≤φ n i ((e i x).1) := by
        rw [←φhead n i]
        exact (φA n i out).le
      exact (dite_eq_right J).trans (min_eq_left (wide.trans (le_max_right _ _))).symm
  have within (n : ℕ) (x : Q) : 0≤d n x ∧ d n x≤1 := by
    by_cases J : ∃ j,x∈A n j
    · rw [show d n x=gap n (Classical.choose J) x from dite_eq_left J]
      exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
    · rw [show d n x=1 from dite_eq_right J]
      exact ⟨zero_le_one,le_rfl⟩
  have gapC (n : ℕ) (i : I) : ContinuousOn (gap n i) (e i).source :=
    (continuous_const.min (continuous_const.max continuous_id)).comp_continuousOn
      ((φC n i).comp_continuousOn (e i).continuousOn.fst)
  have allC (n : ℕ) : Continuous (d n) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases X : x∈⋃ i,(e i).source
    · obtain ⟨i,X⟩ := mem_iUnion.mp X
      exact ((gapC n i).continuousAt ((e i).open_source.mem_nhds X)).congr
        (((e i).open_source.eventually_mem X).mono (fun y Y=>(ownGap n i y Y).symm))
    · have H : x∈W n := fun M=>by
        obtain ⟨i,I⟩ := mem_iUnion.mp M
        exact X (mem_iUnion.mpr ⟨i,ai n i I⟩)
      exact continuousAt_const.congr (((Wopen n).eventually_mem H).mono (fun y Y=>(coreOne n y Y).symm))
  have zero (n : ℕ) (x : Q) (X : x∈K n) :
      d n x=0↔∃ i,x∈(e i).source∧(e i x).1=c n i := by
    constructor
    · intro h
      by_cases J : ∃ j,x∈A n j
      · obtain ⟨i,J⟩ := J
        have E := ai n i J
        have edge : (e i x).1≤c n i := le_of_not_gt (fun z=>X (mem_iUnion.mpr ⟨i,E,z⟩))
        refine ⟨i,E,le_antisymm edge ?_⟩
        by_contra! z
        have pos : 0<φ n i ((e i x).1) := by rw [←φrim n i]; exact φA n i z
        rw [ownGap n i x E] at h
        exact (ne_of_gt (lt_min zero_lt_one (pos.trans_le (le_max_right _ _)))) h
      · exact False.elim (one_ne_zero ((show d n x=1 from dite_eq_right J).symm.trans h))
    · rintro ⟨i,E,t⟩
      change d n x=0
      rw [ownGap n i x E]
      dsimp only [gap]
      rw [t,φrim n i]
      norm_num
  refine ⟨d,?_,?_⟩
  · intro n
    have b0c (i : I) : b₀ i<c n i := (head n i).trans_lt (rim n i)
    have low (i : I) : 1≤φ n i (b₀ i) := by
      rw [←φhead n i]
      exact (φA n i).antitone (head n i)
    obtain ⟨g,_,cc,conn,_,rimRead,_,q,gq⟩ :=
      c30rTod5_the_original_product_ends_produce_one_connected_compact_cut_and_its_exact_physical_signed_radius
        e a b₀ (c n) ab₀ b0c target disj closed old oldC cover (φ n) (φC n) (φA n)
        (φrim n) low i₀ y₀
    refine ⟨cc,conn,allC n,Wopen n,WK n,within n,ownGap n,zero n,coreOne n,?_⟩
    exact ⟨q,(zero n q.val q.property).mpr ((rimRead q.val q.property).mp gq)⟩
  · intro C CC
    filter_upwards [ex.2 C CC] with n N
    exact ⟨W n,Wopen n,N,fun x X=>⟨WK n X,coreOne n x X⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_cofinal_real_truncations_have_an_unchanged_open_room_about_every_fixed_original_compact
