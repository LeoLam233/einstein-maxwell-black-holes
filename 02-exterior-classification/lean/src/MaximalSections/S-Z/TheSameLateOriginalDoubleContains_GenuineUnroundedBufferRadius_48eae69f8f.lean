import C30RTod5EveryOpenTrueHarmonicAnnulusOnTheRetainedOriginalQuotientHasItsExactUnchangedCartesianReaderOnEachSignedFillingPage
import C30RTod5TheSamePhysicalDoubleHasOneOriginalRadialComparisonHeightThroughBothPagesAndItsGenuineRoundedJoin

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {Q I:Type*}[TopologicalSpace Q] [Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]

/-- The true cartesian end shell of the fixed original cut stays
inside its proper signed pages all the way up to the true outer join.
The two radii are read in the same original harmonic chart. -/
theorem c30rTod5_one_actual_late_original_outer_cut_has_its_two_physical_harmonic_annuli_up_to_an_arbitrary_smaller_buffer_radius
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(i:I)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))
    (k:OpenPartialHomeomorph Q SpaceModel)
    (source:(e i).source⊆k.source)
    (read:∀x∈(e i).source,(e i x).1=Real.log ‖k x‖)
    (a:ℝ)(ap:0<a)(cofinal:∀y:SpaceModel,a<‖y‖→y∈k.target ∧ k.symm y∈(e i).source)
    (c:I→ℝ)(φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)
    (atc:φ i (c i)=0)(anti:StrictAnti (φ i))
    (x₀:c30rTod5SameOriginalCut e c)(buffer:ℝ)(bf:buffer≤Real.exp (c i)):
    let K:=c30rTod5SameOriginalCut e c
    let d:K→ℝ:=X.radius∘Subtype.val
    let U:Set Q:={q|q∈(e i).source ∧ a<‖k q‖ ∧ ‖k q‖<buffer}
    let V:Set SpaceModel:={y|a<‖y‖ ∧ ‖y‖<buffer}
    ∃F:Bool→OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel,
      (∀ b x,x∈(F b).source ↔ x.val.2.val∈U ∧ actualFillingDoubleOpenSide d b x) ∧
      (∀b,(F b).target=V) ∧
      (∀b x,F b x=k x.val.2.val) ∧
      (∀b y,y∈V→((F b).symm y).val.2.val=k.symm y) ∧
      (∀b (q:K),q.val∈U→actualFillingDoubleIncl d b q∈(F b).source ∧
        F b (actualFillingDoubleIncl d b q)=k q.val) ∧
      ∀x∈U,(e i x).1<c i ∧ X.radius x=min 1 (φ i (Real.log ‖k x‖)):=by
  classical
  intro K d U V
  have uo:IsOpen U:=by
    change IsOpen ((e i).source∩(fun x:Q=>‖k x‖)⁻¹' (Ioo a buffer))
    exact (k.continuousOn.mono source).norm.isOpen_inter_preimage (e i).open_source isOpen_Ioo
  have early(q:Q)(hq:q∈U):(e i q).1<c i:=by
    have np:0<‖k q‖:=ap.trans hq.2.1
    rw [read q hq.1,←Real.log_exp (c i)]
    exact Real.log_lt_log np (hq.2.2.trans_le bf)
  have kept:U⊆K:=by
    intro q h bad
    obtain ⟨j,hj,dep⟩:=mem_iUnion.mp bad
    by_cases e':i=j
    · exact (not_lt_of_ge (le_of_lt (early q h))) (e'.symm ▸ dep)
    · exact (Set.disjoint_left.mp (sep e')) h.1 hj
  have rad(q:Q)(hq:q∈U):0<φ i ((e i q).1):=
    atc ▸ anti (early q hq)
  have rr(q:Q)(hq:q∈U):X.radius q=min 1 (φ i (Real.log ‖k q‖)):=by
    rw [X.exactClippedRadius i q hq.1,max_eq_right (rad q hq).le,read q hq.1]
  have pos(q:K)(hq:q.val∈U):0<d q:=by
    change 0<X.radius q.val
    rw [rr q.val hq,←read q.val hq.1]
    exact lt_min zero_lt_one (rad q.val hq)
  have E:k '' U=V:=by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq.2
    · intro hy
      obtain ⟨T,L⟩:=cofinal y hy.1
      exact ⟨k.symm y,⟨L,by rw [k.right_inv T];exact hy⟩,k.right_inv T⟩
  obtain ⟨F,Fs,Ft,Fw,Fi,Fi'⟩:=
    c30rTod5_each_actual_open_cartesian_annulus_of_the_retained_base_has_both_real_page_charts_with_the_same_original_harmonic_read
      k d (X.continuousRadius.comp continuous_subtype_val) (fun q=>(X.rangeRadius q.val).1)
      x₀ U uo (fun _ h=>source h.1) kept pos
  refine ⟨F,Fs,fun b=>(Ft b).trans E,Fw,?_,Fi',fun x hx=>⟨early x hx,rr x hx⟩⟩
  exact fun b y hy=>Fi b y (E.symm ▸ hy)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_late_original_outer_cut_has_its_two_physical_harmonic_annuli_up_to_an_arbitrary_smaller_buffer_radius
