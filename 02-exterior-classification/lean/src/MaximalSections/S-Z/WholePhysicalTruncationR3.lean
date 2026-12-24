import TOD4_TOD5_GRAPH_ACTUAL_REAL_COMPARISON_TRUNCATION_IS_CONNECTED_BY_OWN_COLLAR_RETRACTION_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_UNCHANGED_TWO_INTERIORS_AND_THEIR_TRUE_TERMINAL_HALF_COLLARS_BUILD_ONE_CLOSED_SMOOTH_FILLING_ATLAS

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section

/-- The normalized terminal gap is affine in the old physical radius
on each fixed collar. Here `r` is the radius itself, not its depth.
This allows either choice of radius orientation. -/
theorem c30rTod5_the_own_physical_radius_pays_the_normalized_native_cut_gap
    (r : ℝ→ℝ) (R : Continuous r) (b c : ℝ) (H : b<c)
    (direction : StrictMono r ∨ StrictAnti r) :
    ∃ (φ : ℝ→ℝ) (v : ℝ),Continuous φ ∧ StrictAnti φ ∧
      φ c=0 ∧ φ b=1 ∧ v≠0 ∧ ∀ x,φ x=v*(r x-r c) := by
  rcases direction with L|L
  · let d := r c-r b
    have D : 0<d := sub_pos.mpr (L H)
    let v := -d⁻¹
    let φ := fun x=>v*(r x-r c)
    have V : v<0 := neg_neg_of_pos (inv_pos.mpr D)
    have eq : φ b=1 := by
      change -d⁻¹*(r b-r c)=1
      rw [show r b-r c= -d by dsimp only [d]; ring,mul_neg,neg_mul,neg_neg,inv_mul_cancel₀ D.ne']
    exact ⟨φ,v,continuous_const.mul (R.sub continuous_const),
      fun _ _ lt=>mul_lt_mul_of_neg_left (sub_lt_sub_right (L lt) _) V,
      by simp [φ],eq,V.ne,fun _=>rfl⟩
  · let d := r b-r c
    have D : 0<d := sub_pos.mpr (L H)
    let v := d⁻¹
    let φ := fun x=>v*(r x-r c)
    have V : 0<v := inv_pos.mpr D
    have eq : φ b=1 := inv_mul_cancel₀ D.ne'
    exact ⟨φ,v,continuous_const.mul (R.sub continuous_const),
      fun _ _ lt=>mul_lt_mul_of_pos_left (sub_lt_sub_right (L lt) _) V,
      by simp [φ],eq,V.ne',fun _=>rfl⟩

set_option maxHeartbeats 0 in
/-- One finite family of actual disjoint product ends yields one
compact connected un-doubled copy and a common nonnegative
defining radius. In an end room the defining radius is the
chosen *physical radial gap*, up to truncation away from the
seam. The logarithmic depth is used only to choose the cut,
not as the signed normal coordinate of the filled metric. -/
theorem c30rTod5_the_original_product_ends_produce_one_connected_compact_cut_and_its_exact_physical_signed_radius
    {Q I : Type*} [TopologicalSpace Q] [PreconnectedSpace Q] [Finite I]
    {Y : I→Type*} [∀ i,TopologicalSpace (Y i)] [∀ i,CompactSpace (Y i)]
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i))
    (a b c : I→ℝ) (ab : ∀ i,a i<b i) (bc : ∀ i,b i<c i)
    (target : ∀ i,(e i).target=Ioi (a i)×ˢ(univ : Set (Y i)))
    (separate : Pairwise (Disjoint on (fun i=>(e i).source)))
    (closed : ∀ i,IsClosed {x:Q|x∈(e i).source ∧ b i≤(e i x).1})
    (old : Set Q) (oldC : IsCompact old)
    (cover : ∀ x,x∈old ∨ ∃ i,x∈(e i).source∧b i≤(e i x).1)
    (φ : I→ℝ→ℝ) (φC : ∀ i,Continuous (φ i)) (φA : ∀ i,StrictAnti (φ i))
    (φ₀ : ∀ i,φ i (c i)=0) (φ₁ : ∀ i,1≤φ i (b i))
    (i₀ : I) (y₀ : Y i₀) :
    let T (i : I) := {x : Q|x∈(e i).source ∧ c i<(e i x).1}
    let K := (⋃ i,T i)ᶜ
    ∃ (d : Q→ℝ),Continuous d ∧ IsCompact K ∧ IsConnected K ∧
      (∀ x,0≤d x∧d x≤1) ∧
      (∀ x∈K,d x=0↔∃ i,x∈(e i).source∧(e i x).1=c i) ∧
      (∀ i x,x∈(e i).source→φ i ((e i x).1)∈Icc (0:ℝ) 1→
        d x=φ i ((e i x).1)) ∧
      ∃ x : K,d x.val=0 := by
  classical
  intro T K
  let B (i : I) := {x:Q|x∈(e i).source ∧ b i≤(e i x).1}
  let U (i : I) := (e i).source
  have Bo (i : I) : IsClosed (B i) := closed i
  have Uo (i : I) : IsOpen (U i) := (e i).open_source
  have Bu (i : I) : B i⊆U i := fun _ H=>H.1
  have Tb (i : I) : T i⊆B i := fun _ H=>⟨H.1,(bc i).le.trans H.2.le⟩
  have To (i : I) : IsOpen (T i) :=
    ((e i).continuousOn.fst).isOpen_inter_preimage (Uo i) isOpen_Ioi
  have Kcl : IsClosed K := (isOpen_iUnion To).isClosed_compl
  let A (i : I) : Set (ℝ×Y i) := Icc (b i) (c i)×ˢ(univ : Set (Y i))
  have Au (i : I) : A i⊆(e i).target := by
    intro z Z
    rw [target i]
    exact ⟨(ab i).trans_le Z.1.1,mem_univ _⟩
  have ac (i : I) : IsCompact ((e i).symm '' A i) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      ((e i).symm.continuousOn.mono (Au i))
  have Kcov : K⊆old∪⋃ i,(e i).symm '' A i := by
    intro x X
    rcases cover x with o|⟨i,S,H⟩
    · exact Or.inl o
    · have t : (e i x).1≤c i := le_of_not_gt (fun P=>X (mem_iUnion.mpr ⟨i,S,P⟩))
      exact Or.inr (mem_iUnion.mpr ⟨i,e i x,⟨⟨H,t⟩,mem_univ _⟩,(e i).left_inv S⟩)
  have Kc : IsCompact K := (oldC.union (isCompact_iUnion ac)).of_isClosed_subset Kcl Kcov
  let clamp (i : I) (z : ℝ×Y i) := (min z.1 (c i),z.2)
  let r (i : I) : Q→Q := (e i).symm∘clamp i∘e i
  have cl (i : I) (z : ℝ×Y i) (Z : z∈(e i).target) : clamp i z∈(e i).target := by
    rw [target i] at Z ⊢
    exact ⟨lt_min Z.1 ((ab i).trans (bc i)),mem_univ _⟩
  have cc (i : I) : Continuous (clamp i) :=
    (continuous_fst.min continuous_const).prodMk continuous_snd
  have rc (i : I) : ContinuousOn (r i) (U i) :=
    (e i).symm.continuousOn.comp ((cc i).continuousOn.comp (e i).continuousOn (fun _ _=>mem_univ _))
      (fun x X=>cl i (e i x) ((e i).map_source X))
  have rfix (i : I) (x : Q) (X : x∈U i) (N : x∉T i) : r i x=x := by
    have p : (e i x).1≤c i := le_of_not_gt (fun H=>N ⟨X,H⟩)
    change (e i).symm (clamp i (e i x))=x
    rw [show clamp i (e i x)=e i x from Prod.ext (min_eq_left p) rfl,(e i).left_inv X]
  have rs (i : I) (x : Q) (X : x∈U i) : r i x∈U i ∧ r i x∉T i := by
    have C := cl i (e i x) ((e i).map_source X)
    refine ⟨(e i).symm.map_source C,fun H=>?_⟩
    have q : c i<(e i (r i x)).1 := H.2
    change c i<(e i ((e i).symm (clamp i (e i x)))).1 at q
    rw [(e i).right_inv C] at q
    exact (not_lt_of_ge (min_le_right _ _)) q
  have pre : IsPreconnected K := by
    obtain ⟨_,_,_,_,P⟩ :=
      actualGraph_same_finite_true_end_collars_retract_onto_original_comparison_region U B T Uo Bo Bu Tb
        separate r rc rfix rs
    exact P
  let gap (i : I) (x : Q) := min (1:ℝ) (max 0 (φ i ((e i x).1)))
  let cap (r : ℝ) := min 1 (max 0 r)
  have capC : Continuous cap := continuous_const.min (continuous_const.max continuous_id)
  have gc (i : I) : ContinuousOn (gap i) (U i) :=
    capC.comp_continuousOn ((φC i).comp_continuousOn (e i).continuousOn.fst)
  let d (x : Q) : ℝ := if H : ∃ i,x∈B i then gap (Classical.choose H) x else 1
  have dg (i : I) (x : Q) (X : x∈U i) : d x=gap i x := by
    by_cases H : ∃ j,x∈B j
    · have j : Classical.choose H=i := by
        by_contra N
        exact Set.disjoint_left.mp (separate N) (Bu _ (Classical.choose_spec H)) X
      rw [show d x=gap (Classical.choose H) x from dite_eq_left H,j]
    · have b' : (e i x).1≤b i := le_of_lt (lt_of_not_ge (fun E=>H ⟨i,X,E⟩))
      have F : 1≤φ i ((e i x).1) := (φ₁ i).trans ((φA i).antitone b')
      have G : 1≤max 0 (φ i ((e i x).1)) := F.trans (le_max_right _ _)
      exact (dite_eq_right H).trans (min_eq_left G).symm
  have dc : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases X : x∈⋃ i,U i
    · obtain ⟨i,X⟩ := mem_iUnion.mp X
      exact ((gc i).continuousAt ((Uo i).mem_nhds X)).congr
        (((Uo i).eventually_mem X).mono (fun y Y=>(dg i y Y).symm))
    · have N : x∈(⋃ i,B i)ᶜ := fun H=>by
        obtain ⟨j,J⟩ := mem_iUnion.mp H
        exact X (mem_iUnion.mpr ⟨j,Bu j J⟩)
      exact continuousAt_const.congr (((isClosed_iUnion_of_finite Bo).isOpen_compl.eventually_mem N).mono
        (fun y Y=>(show d y=1 from dite_eq_right (fun ⟨i,H⟩=>Y (mem_iUnion.mpr ⟨i,H⟩))).symm))
  have val (x : Q) : 0≤d x ∧ d x≤1 := by
    by_cases H : ∃ i,x∈B i
    · rw [show d x=gap (Classical.choose H) x from dite_eq_left H]
      exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
    · rw [show d x=1 from dite_eq_right H]
      exact ⟨zero_le_one,le_rfl⟩
  have exactGap (i : I) (x : Q) (X : x∈U i)
      (V : φ i ((e i x).1)∈Icc (0:ℝ) 1) : d x=φ i ((e i x).1) := by
    rw [dg i x X,show gap i x=min 1 (max 0 (φ i ((e i x).1))) from rfl,
      max_eq_right V.1,min_eq_right V.2]
  have zero (x : Q) (X : x∈K) : d x=0 ↔ ∃ i,x∈U i ∧ (e i x).1=c i := by
    constructor
    · intro Z
      by_cases H : ∃ i,x∈B i
      · obtain ⟨i,I⟩ := H
        have XU := Bu i I
        refine ⟨i,XU,?_⟩
        have n : (e i x).1≤c i := le_of_not_gt (fun L=>X (mem_iUnion.mpr ⟨i,XU,L⟩))
        apply le_antisymm n
        by_contra! L
        have f : 0<φ i ((e i x).1) := by
          rw [←φ₀ i]
          exact φA i L
        rw [dg i x XU] at Z
        exact (ne_of_gt (lt_min zero_lt_one (f.trans_le (le_max_right _ _)))) Z
      · exact False.elim ((one_ne_zero : (1:ℝ)≠0) ((show d x=1 from dite_eq_right H).symm.trans Z))
    · rintro ⟨i,I,E⟩
      rw [dg i x I,show gap i x=min 1 (max 0 (φ i ((e i x).1))) from rfl,E,φ₀ i]
      norm_num
  let p := (e i₀).symm (c i₀,y₀)
  have P : (c i₀,y₀)∈(e i₀).target := by
    rw [target i₀]
    exact ⟨(ab i₀).trans (bc i₀),mem_univ _⟩
  have pu : p∈U i₀ := (e i₀).symm.map_source P
  have pr : (e i₀ p).1=c i₀ := congrArg Prod.fst ((e i₀).right_inv P)
  have pk : p∈K := by
    intro H
    obtain ⟨i,J⟩ := mem_iUnion.mp H
    by_cases E : i₀=i
    · subst i
      exact (lt_irrefl _ : ¬c i₀<c i₀) (pr ▸ J.2)
    · exact Set.disjoint_left.mp (separate E) pu J.1
  exact ⟨d,dc,Kc,⟨⟨p,pk⟩,pre⟩,val,zero,exactGap,
    ⟨⟨p,pk⟩,(zero p pk).2 ⟨i₀,pu,pr⟩⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_own_physical_radius_pays_the_normalized_native_cut_gap
#print axioms EMClassification.Tod4.c30rTod5_the_original_product_ends_produce_one_connected_compact_cut_and_its_exact_physical_signed_radius
