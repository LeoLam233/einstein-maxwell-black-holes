import C30RTod5WholePhysicalTruncationR3
import C30RTod5OneTrueFiniteCollarRosterCoversThePhysicalDoubleByOriginalSwitchAndCapRoomsR2

namespace EMClassification.Tod4
open Set Function Filter
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {Q N : Type*} [TopologicalSpace Q] [Fintype N]
variable {Y : N → Type*} [∀ l,TopologicalSpace (Y l)]

/-- The actual cut is measured in the given original orbit charts.
Keeping the entire clipped gap, rather than just its values in the
terminal half room, is what makes the model shell a closed subset of
the one physical compact cut. -/
def c30rTod5SameOriginalCut (e : ∀ l,OpenPartialHomeomorph Q (ℝ×Y l)) (c : N → ℝ) :
    Set Q := (⋃ l,{q : Q | q∈(e l).source ∧ c l<(e l q).1})ᶜ

structure C30RTod5SamePhysicalCutRadius
    (e : ∀ l,OpenPartialHomeomorph Q (ℝ×Y l)) (c : N → ℝ) (φ : N → ℝ → ℝ) where
  radius : Q → ℝ
  continuousRadius : Continuous radius
  compactCut : IsCompact (c30rTod5SameOriginalCut e c)
  connectedCut : IsConnected (c30rTod5SameOriginalCut e c)
  rangeRadius : ∀ q,0≤radius q ∧ radius q≤1
  exactClippedRadius : ∀ l q,q∈(e l).source → radius q=min 1 (max 0 (φ l ((e l q).1)))
  zeroSection : ∀ q∈c30rTod5SameOriginalCut e c,
    radius q=0 ↔ ∃ l,q∈(e l).source∧(e l q).1=c l
  nonemptyRim : ∃ q : c30rTod5SameOriginalCut e c, radius q.val=0

/-- A genuinely disjoint family of all original product ends builds its
own full physical gap on the very same cut used for the exhaustion. On
an inner end this gap will be the physical radius minus its cut value;
on the ADM end it is the reversed physical radial gap. There is no
assumed behavior of a separately chosen defining function. -/
theorem c30rTod5_all_actual_product_ends_make_their_own_fully_clipped_original_cut_radius
    [PreconnectedSpace Q] [∀ l,CompactSpace (Y l)]
    (e : ∀ l,OpenPartialHomeomorph Q (ℝ×Y l)) (a b c : N → ℝ)
    (ab : ∀ l,a l<b l) (bc : ∀ l,b l<c l)
    (target : ∀ l,(e l).target=Ioi (a l)×ˢ(univ : Set (Y l)))
    (separate : Pairwise (Disjoint on (fun l=>(e l).source)))
    (closed : ∀ l,IsClosed {q : Q|q∈(e l).source∧b l≤(e l q).1})
    (old : Set Q) (oldC : IsCompact old)
    (cover : ∀ q,q∈old∨∃ l,q∈(e l).source∧b l≤(e l q).1)
    (φ : N → ℝ → ℝ) (φC : ∀ l,Continuous (φ l)) (φA : ∀ l,StrictAnti (φ l))
    (φ₀ : ∀ l,φ l (c l)=0) (φ₁ : ∀ l,1≤φ l (b l))
    (l₀ : N) (y₀ : Y l₀) :
    Nonempty (C30RTod5SamePhysicalCutRadius e c φ) := by
  classical
  obtain ⟨d₀,_,Kc,Kn,_,zero₀,exact₀,q₀⟩ :=
    c30rTod5_the_original_product_ends_produce_one_connected_compact_cut_and_its_exact_physical_signed_radius
      e a b c ab bc target separate closed old oldC cover φ φC φA φ₀ φ₁ l₀ y₀
  let U (l : N) := (e l).source
  let B (l : N) : Set Q := {q | q∈U l∧b l≤(e l q).1}
  let cap (t : ℝ) := min 1 (max 0 t)
  let g (l : N) (q : Q) := cap (φ l ((e l q).1))
  let d (q : Q) := if qB : ∃ l,q∈B l then g (Classical.choose qB) q else 1
  have readGap (l : N) (q : Q) (X : q∈U l) : d q=g l q := by
    by_cases h : ∃ k,q∈B k
    · have k : Classical.choose h=l := by
        by_contra n
        exact Set.disjoint_left.mp (separate n) (Classical.choose_spec h).1 X
      exact (dite_eq_left h).trans (congrArg (fun j=>g j q) k)
    · have high : 1≤φ l ((e l q).1) :=
        (φ₁ l).trans ((φA l).antitone ((le_of_lt (lt_of_not_ge (fun j=>h ⟨l,X,j⟩)))))
      exact (dite_eq_right h).trans (min_eq_left (high.trans (le_max_right _ _))).symm
  have dc : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases K : q∈⋃ l,U l
    · obtain ⟨l,X⟩ := mem_iUnion.mp K
      have capC : Continuous cap := continuous_const.min (continuous_const.max continuous_id)
      have gC : ContinuousOn (g l) (U l) :=
        capC.comp_continuousOn ((φC l).comp_continuousOn (e l).continuousOn.fst)
      exact (gC.continuousAt ((e l).open_source.mem_nhds X)).congr
        (((e l).open_source.eventually_mem X).mono (fun p P=>(readGap l p P).symm))
    · have n : q∈(⋃ l,B l)ᶜ := fun hb=>by
        obtain ⟨l,L⟩ := mem_iUnion.mp hb
        exact K (mem_iUnion.mpr ⟨l,L.1⟩)
      have op : IsOpen (⋃ l,B l)ᶜ := (isClosed_iUnion_of_finite closed).isOpen_compl
      exact continuousAt_const.congr ((op.eventually_mem n).mono
        (fun p P=>(show d p=1 from dite_eq_right (fun ⟨l,L⟩=>P (mem_iUnion.mpr ⟨l,L⟩))).symm))
  have vals (p : Q) : 0≤d p∧d p≤1 := by
    by_cases h : ∃ l,p∈B l
    · rw [show d p=g (Classical.choose h) p from dite_eq_left h]
      exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
    · rw [show d p=1 from dite_eq_right h]
      exact ⟨zero_le_one,le_rfl⟩
  have zero (p : Q) (P : p∈c30rTod5SameOriginalCut e c) :
      d p=0↔∃ l,p∈U l∧(e l p).1=c l := by
    constructor
    · intro Z
      by_cases h : ∃ l,p∈B l
      · obtain ⟨l,L⟩ := h
        have R : (e l p).1≤c l := le_of_not_gt (fun t=>P (mem_iUnion.mpr ⟨l,L.1,t⟩))
        refine ⟨l,L.1,le_antisymm R ?_⟩
        by_contra! t
        have t₀ : 0<φ l ((e l p).1) := (φ₀ l) ▸ φA l t
        rw [readGap l p L.1] at Z
        exact (ne_of_gt (lt_min zero_lt_one (t₀.trans_le (le_max_right _ _)))) Z
      · exact False.elim (one_ne_zero ((show d p=1 from dite_eq_right h).symm.trans Z))
    · rintro ⟨l,L,t⟩
      rw [readGap l p L]
      simp [g,cap,t,φ₀ l]
  obtain ⟨q,Q⟩ := q₀
  refine ⟨⟨d,dc,Kc,Kn,vals,readGap,zero,?_⟩⟩
  exact ⟨q,(zero q.val q.property).mpr ((zero₀ q.val q.property).mp Q)⟩

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed model side and the terminal chart cover are consequences
of one and the same original cut. The three switch widths are measured
in its own gap, not in the logarithmic variable used to exhaust the
orbit space. Only genuine terminal charts of the marked ends are
supplied: disjointness, closed shells, and the seam ownership are not
additional hypotheses. -/
def C30RTod5SamePhysicalCutRadius.toActualShellRoster
    {e : ∀ l,OpenPartialHomeomorph Q (ℝ×Y l)} {c : N → ℝ} {φ : N → ℝ → ℝ}
    (X : C30RTod5SamePhysicalCutRadius e c φ)
    (A : ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius ∘ (Subtype.val : c30rTod5SameOriginalCut e c → Q)) Q T E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (lab : T → N)
    (b lo hi top : N → ℝ) (lo₀ : ∀ l,0<lo l) (lohi : ∀ l,lo l<hi l)
    (hit : ∀ l,hi l<top l) (t1 : ∀ l,top l<1)
    (cl : ∀ l,IsClosed {q : Q|q∈(e l).source∧b l≤(e l q).1})
    (anti : ∀ l,StrictAnti (φ l)) (deep : ∀ l,1≤φ l (b l))
    (apart : Pairwise (Disjoint on (fun l=>(e l).source)))
    (chart : ∀ l (q : c30rTod5SameOriginalCut e c),q.val∈(e l).source → 
      φ l ((e l q.val).1)<top l → ∃ j,lab j=l∧q∈(A.terminal j).source) :
    C30RTod5ActualSameTruncationShellRoster A L N where
  side l := Subtype.val ⁻¹' (e l).source
  sideOpen l := (e l).open_source.preimage continuous_subtype_val
  sideDisjoint l k different := Set.disjoint_left.mpr (fun _ h e=>Set.disjoint_left.mp (apart different) h e)
  lo := lo
  hi := hi
  hiOpen := top
  loPositive := lo₀
  loLtHi := lohi
  hiLtOpen := hit
  nativeClosed l := by
    have E : {q : c30rTod5SameOriginalCut e c|q.val∈(e l).source∧X.radius q.val≤hi l} =
        (Subtype.val ⁻¹' {q : Q|q∈(e l).source∧b l≤(e l q).1})∩
          {q : c30rTod5SameOriginalCut e c| X.radius q.val≤hi l} := by
      ext q
      constructor
      · rintro ⟨u,r⟩
        refine ⟨⟨u,?_⟩,r⟩
        by_contra! short
        have M : 1≤φ l ((e l q.val).1) := (deep l).trans ((anti l).antitone short.le)
        rw [X.exactClippedRadius l q.val u,min_eq_left (M.trans (le_max_right _ _))] at r
        exact not_le_of_gt ((hit l).trans (t1 l)) r
      · rintro ⟨⟨u,_⟩,r⟩
        exact ⟨u,r⟩
    change IsClosed {q : c30rTod5SameOriginalCut e c|q.val∈(e l).source∧X.radius q.val≤hi l}
    rw [E]
    exact ((cl l).preimage continuous_subtype_val).inter
      (isClosed_le (X.continuousRadius.comp continuous_subtype_val) continuous_const)
  allJoins q h := by
    obtain ⟨l,side,_⟩ := (X.zeroSection q.val q.property).mp h
    exact ⟨l,side⟩
  label := lab
  nativeRoom l q side h := by
    have R : φ l ((e l q.val).1)<top l := by
      by_contra! a
      have L : top l≤X.radius q.val := by
        rw [X.exactClippedRadius l q.val side]
        exact le_min (t1 l).le (a.trans (le_max_right _ _))
      exact not_le_of_gt h L
    exact chart l q side R

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_all_actual_product_ends_make_their_own_fully_clipped_original_cut_radius
#print axioms EMClassification.Tod4.C30RTod5SamePhysicalCutRadius.toActualShellRoster
