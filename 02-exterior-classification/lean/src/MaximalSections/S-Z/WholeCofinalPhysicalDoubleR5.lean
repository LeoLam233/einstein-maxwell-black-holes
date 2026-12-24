import C30RTod5ActualProductRimsR4
import C30RTod5NativeExponentialRadialChartR3

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology ContDiff Manifold
noncomputable section

set_option maxHeartbeats 0 in
/-- One genuine, disjoint, finite roster of the original product
ends on Q produces the identity double at *all* later native
cuts. Its cutoff radii are the original radii, not new levels
selected by an atlas. Its whole terminal set is indexed injectively
by the original angular spaces, and the signed chart flips exactly
the original two copies of each such label. -/
theorem c30rTod5_the_original_full_product_roster_gives_the_same_closed_double_at_every_cofinal_cut
    {Q I E : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [PreconnectedSpace Q] [Finite I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : I→Type*} [∀ i,TopologicalSpace (Y i)] [∀ i,CompactSpace (Y i)] {J : I→Type*}
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i))
    (a b c : I→ℝ) (ab : ∀ i,a i<b i) (bc : ∀ i,b i<c i)
    (target : ∀ i,(e i).target=Ioi (a i)×ˢ(univ : Set (Y i)))
    (sep : Pairwise (Disjoint on (fun i=>(e i).source)))
    (closed : ∀ i,IsClosed {x:Q|x∈(e i).source∧b i≤(e i x).1})
    (old : Set Q) (oc : IsCompact old)
    (cover : ∀ x,x∈old ∨ ∃ i,x∈(e i).source∧b i≤(e i x).1)
    (outer : I→Bool) (θ : ∀ i,J i→OpenPartialHomeomorph (Y i) E)
    (θcov : ∀ i y,∃ j,y∈(θ i j).source)
    (θdiff : ∀ i (j k : J i),ContDiffOn ℝ ∞ ((θ i k)∘(θ i j).symm)
      {z|z∈(θ i j).target∧(θ i j).symm z∈(θ i k).source})
    (f : Q→OpenPartialHomeomorph Q (ℝ×E)) (fc : ∀ x,x∈(f x).source)
    (compatible : ∀ p : I→OpenPartialHomeomorph ℝ ℝ,
      (∀ i,ContDiff ℝ ∞ (p i) ∧ ContDiffOn ℝ ∞ (p i).symm (p i).target) →
      let g : (Q⊕(Σ i,J i))→OpenPartialHomeomorph Q (ℝ×E) :=
        fun j=>j.elim f (c30rTod5PhysicalRimChart e p θ)
      ∀ i k,ContDiffOn ℝ ∞ ((g k)∘(g i).symm)
        {z|z∈(g i).target ∧ (g i).symm z∈(g k).source})
    (i₀ : I) (y₀ : Y i₀) :
    let K : Set Q := (⋃ i,{x:Q|x∈(e i).source∧c i<(e i x).1})ᶜ
    ∃ (d : Q→ℝ) (p : I→OpenPartialHomeomorph ℝ ℝ) (v : I→ℝ),
      Continuous d ∧ IsCompact K ∧ IsConnected K ∧ (∀ i,v i≠0) ∧
      (∀ i x,let s : ℝ := if outer i then 1 else -1
        p i x=v i*(Real.exp (s*x)-Real.exp (s*c i))) ∧
      let iK : K→ℝ := fun x=>d x.val
      ∃ (A : ActualFillingOriginalInteriorAndTerminalCharts iK Q (Σ i,J i) E)
        (rim : (Σ i,Y i)→K),
        Injective rim ∧ ((range rim)={x|iK x=0}) ∧
        (∀ l,(rim l).val∈(e l.1).source ∧ e l.1 (rim l).val=(c l.1,l.2)) ∧
        (∀ l,actualFillingDoubleIncl iK false (rim l)=actualFillingDoubleIncl iK true (rim l)) ∧
        (∀ i x,x∈(A.core i).source→A.core i x=f i x.val) ∧
        (∀ j x,x∈(A.terminal j).source→
          (((A.terminal j) x).1.val,((A.terminal j) x).2)=c30rTod5PhysicalRimChart e p θ j x.val) ∧
        let _ : ChartedSpace (ℝ×E) (ActualFillingDouble iK) :=
          A.closedWrittenDoubleCover.sameChartedSpace iK
        CompactSpace (ActualFillingDouble iK) ∧ ConnectedSpace (ActualFillingDouble iK) ∧
          T2Space (ActualFillingDouble iK) ∧ SecondCountableTopology (ActualFillingDouble iK) ∧
          IsManifold (modelWithCornersSelf ℝ (ℝ×E)) ∞ (ActualFillingDouble iK) := by
  classical
  intro K
  choose φ v p φC φA φ0 φ1 vn vread ps pe pc pφ pg pgs using fun i =>
    c30rTod5_real_exponential_depth_gives_a_genuine_smooth_physical_gap_chart (outer i) (b i) (c i) (bc i)
  obtain ⟨d,dC,kc,kn,dr,zero,gap,jo⟩ :=
    c30rTod5_the_original_product_ends_produce_one_connected_compact_cut_and_its_exact_physical_signed_radius
      e a b c ab bc target sep closed old oc cover φ φC φA φ0 (fun i=>(φ1 i).ge) i₀ y₀
  let B := c30rTod5TheRealProductEndAtlasPaysTheWholeAmbientCutAtlas
    e b c bc sep closed d (fun x=>(dr x).1) φ φA φ0 gap p pc
    (fun i x X=>⟨pe i x,pφ i x X⟩) θ θcov θdiff f fc
    (compatible p (fun i=>⟨pg i,pgs i⟩)) zero
  obtain ⟨A,core,terminal,H⟩ :=
    B.produces_same_closed_double dC (fun x _=>(dr x).1) kc kn jo
  have et (l : Σ i,Y i) : (c l.1,l.2)∈(e l.1).target := by
    rw [target]
    exact ⟨(ab l.1).trans (bc l.1),mem_univ _⟩
  let q (l : Σ i,Y i) := (e l.1).symm (c l.1,l.2)
  have qe (l : Σ i,Y i) : q l∈(e l.1).source := (e l.1).symm.map_source (et l)
  have qr (l : Σ i,Y i) : e l.1 (q l)=(c l.1,l.2) := (e l.1).right_inv (et l)
  have qk (l : Σ i,Y i) : q l∈K := by
    intro L
    obtain ⟨j,U,T⟩ := mem_iUnion.mp L
    by_cases h : l.1=j
    · subst j
      rw [qr l] at T
      exact (lt_irrefl _) T
    · exact Set.disjoint_left.mp (sep h) (qe l) U
  let rim (l : Σ i,Y i) : K := ⟨q l,qk l⟩
  have dz (l : Σ i,Y i) : d (rim l).val=0 :=
    (zero _ (qk l)).2 ⟨l.1,qe l,congrArg Prod.fst (qr l)⟩
  have inj : Injective rim := by
    rintro ⟨i,y⟩ ⟨j,z⟩ eq
    have qequality : q ⟨i,y⟩=q ⟨j,z⟩ := congrArg Subtype.val eq
    by_cases h : i=j
    · subst j
      have E := congrArg (fun x : Q=>e i x) qequality
      rw [qr ⟨i,y⟩,qr ⟨i,z⟩] at E
      exact congrArg (fun u : Y i=>(⟨i,u⟩ : Σ i,Y i)) (congrArg Prod.snd E)
    · exact False.elim (Set.disjoint_left.mp (sep h) (qe ⟨i,y⟩) (qequality.symm ▸ qe ⟨j,z⟩))
  have seq : range rim={x|d x.val=0} := by
    ext x
    constructor
    · rintro ⟨l,rfl⟩
      exact dz l
    · intro Z
      obtain ⟨i,S,E⟩ := (zero _ x.property).1 Z
      let l : Σ i,Y i := ⟨i,(e i x.val).2⟩
      use l
      apply Subtype.ext
      change (e i).symm (c i,(e i x.val).2)=x.val
      rw [←E,(e i).left_inv S]
  have copies (l : Σ i,Y i) :
      actualFillingDoubleIncl (fun x : K=>d x.val) false (rim l)=
      actualFillingDoubleIncl (fun x : K=>d x.val) true (rim l) := by
    apply Subtype.ext
    change (-d (rim l).val,rim l)=(d (rim l).val,rim l)
    rw [dz l,neg_zero]
  exact ⟨d,p,v,dC,kc,kn,vn,(fun i x=>(pe i x).trans (vread i x)), A,rim,inj,seq,fun l=>⟨qe l,qr l⟩,copies,core,terminal,H⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_full_product_roster_gives_the_same_closed_double_at_every_cofinal_cut
