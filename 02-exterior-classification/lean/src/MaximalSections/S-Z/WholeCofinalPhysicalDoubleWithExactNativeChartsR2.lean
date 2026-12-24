import C30RTod5WholeCofinalPhysicalDoubleR5

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section

private theorem c30rTod5_restrict_ambient_chart_to_actual_open_core
    {Q Z : Type*} [TopologicalSpace Q] [TopologicalSpace Z]
    (K O : Set Q) (x₀ : K) (oo : IsOpen O) (oku : O⊆K)
    (e : OpenPartialHomeomorph Q Z) :
    ∃ c : OpenPartialHomeomorph K Z,
      c.source=Subtype.val ⁻¹' (e.source ∩ O) ∧
      c.target=e.target ∩ e.symm ⁻¹' O ∧
      (∀ x∈c.source,c x=e x.val) ∧
      (∀ z∈c.target,(c.symm z).val=e.symm z) := by
  classical
  let U : Set K := Subtype.val ⁻¹' (e.source∩O)
  let V : Set Z := e.target∩e.symm ⁻¹' O
  let f : K→Z := fun x=>e x.val
  let g (z : Z) : K := if h : e.symm z∈K then ⟨e.symm z,h⟩ else x₀
  have gv (z) (Z : z∈V) : (g z).val=e.symm z := by simp only [g,dite_eq_left (oku Z.2)]
  have ofU : IsOpen U := (e.open_source.inter oo).preimage continuous_subtype_val
  have ofV : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target oo
  have fv (x) (X : x∈U) : f x∈V := by
    refine ⟨e.map_source X.1,?_⟩
    change e.symm (e x.val)∈O
    rw [e.left_inv X.1]
    exact X.2
  have gu (z) (Z : z∈V) : g z∈U := by
    change (g z).val∈e.source∩O
    rw [gv z Z]
    exact ⟨e.symm.map_source Z.1,Z.2⟩
  have gf (x) (X : x∈U) : g (f x)=x := Subtype.ext ((gv _ (fv _ X)).trans (e.left_inv X.1))
  have fg (z) (Z : z∈V) : f (g z)=z := by
    change e (g z).val=z
    rw [gv z Z,e.right_inv Z.1]
  have fc : ContinuousOn f U := e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ X=>X.1)
  have gc : ContinuousOn g V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have A : Continuous (fun z : V=>e.symm z.val) :=
      continuousOn_iff_continuous_domRestrict.mp (e.continuousOn_symm.mono inter_subset_left)
    have B := A.congr (fun z : V=>(gv z.val z.property).symm)
    exact B.subtype_mk (fun z=>(g z.val).property)
  let C : OpenPartialHomeomorph K Z :=
    { toPartialEquiv :=
        { toFun := f
          invFun := g
          source := U
          target := V
          map_source' := fv
          map_target' := gu
          left_inv' := gf
          right_inv' := fg }
      open_source := ofU
      open_target := ofV
      continuousOn_toFun := fc
      continuousOn_invFun := gc }
  exact ⟨C,rfl,rfl,fun _ _=>rfl,gv⟩


set_option maxHeartbeats 0 in
/-- Derive the smooth identity double of the *actual* cut from
its ambient atlas, without an abstract manifold or an unrelated
collar. Both inclusion maps and the reflected signed coordinate
are retained for setting up the physical filled metric. -/
theorem C30RTod5ActualAmbientCutAtlas.produces_same_closed_double_with_the_exact_original_chart_restrictions
    {Q E I J : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set Q} {d : Q→ℝ}
    (B : C30RTod5ActualAmbientCutAtlas (I:=I) (J:=J) (E:=E) K d)
    (dC : Continuous d) (d₀ : ∀ x∈K,0≤d x) (kc : IsCompact K) (kn : IsConnected K)
    (join : ∃ x : K,d x.val=0) :
    let u : K→ℝ := fun x=>d x.val
    ∃ A : ActualFillingOriginalInteriorAndTerminalCharts u I J E,
      (∀ i,
        (A.core i).source=Subtype.val ⁻¹' ((B.chart (.inl i)).source∩{x:Q|x∈K∧0<d x}) ∧
        (A.core i).target=(B.chart (.inl i)).target∩(B.chart (.inl i)).symm ⁻¹' {x:Q|x∈K∧0<d x}) ∧
      (∀ i,∀ x∈(A.core i).source,A.core i x=B.chart (.inl i) x.val) ∧
      (∀ j,∀ x∈(A.terminal j).source,
        (((A.terminal j) x).1.val,((A.terminal j) x).2)=B.chart (.inr j) x.val) ∧
      let _ : ChartedSpace (ℝ×E) (ActualFillingDouble u) :=
        A.closedWrittenDoubleCover.sameChartedSpace u
      CompactSpace (ActualFillingDouble u) ∧ ConnectedSpace (ActualFillingDouble u) ∧
        T2Space (ActualFillingDouble u) ∧ SecondCountableTopology (ActualFillingDouble u) ∧
        IsManifold (modelWithCornersSelf ℝ (ℝ×E)) ∞ (ActualFillingDouble u) := by
  classical
  intro u
  obtain ⟨x₀,h₀⟩ := join
  let P : Set Q := {x:Q|x∈K∧0<d x}
  let e (i : I) := B.chart (.inl i)
  let j (k : J) := B.chart (.inr k)
  let V : Ici (0:ℝ)×E→ℝ×E := fun z=>(z.1.val,z.2)
  choose C cs ct cf cg using fun i =>
    c30rTod5_restrict_ambient_chart_to_actual_open_core K P x₀ B.interior
      (fun _ h=>h.1) (e i)
  have ex (k : J) :
      ∃ D : OpenPartialHomeomorph K (Ici (0:ℝ)×E),
        D.source=Subtype.val ⁻¹' (j k).source ∧ D.target=V ⁻¹' (j k).target ∧
        (∀ x∈D.source,V (D x)=j k x.val) ∧
        (∀ y∈D.target,(D.symm y).val=(j k).symm (V y)) := by
    obtain ⟨D,S,T,F,G,_⟩ :=
      c30rTod5_the_actual_physical_cut_has_its_own_half_chart_and_its_same_signed_double_chart
        K x₀ (j k) u (fun x=>d₀ x.val x.property) (B.rimCut k)
        (fun x s=>B.rimValue k x.val x.property s)
    exact ⟨D,S,T,F,G⟩
  choose D ds dt df dg using ex
  have Csrc (i : I) (x : K) (X : x∈(C i).source) : x.val∈(e i).source∩P := by
    rw [cs i] at X
    exact X
  have Ctgt (i : I) (y : ℝ×E) (Y : y∈(C i).target) : y∈(e i).target := by
    rw [ct i] at Y
    exact Y.1
  have Dsrc (k : J) (x : K) (X : x∈(D k).source) : x.val∈(j k).source := by
    rw [ds k] at X
    exact X
  have Dtgt (k : J) (y : Ici (0:ℝ)×E) (Y : y∈(D k).target) : V y∈(j k).target := by
    rw [dt k] at Y
    exact Y
  have pos (i : I) (x : K) (X : x∈(C i).source) : 0<u x := (Csrc i x X).2.2
  have read (k : J) (x : K) (X : x∈(D k).source) : ((D k) x).1.val=u x := by
    have T : ((D k) x).1.val=(j k x.val).1 := congrArg (fun p : ℝ×E=>p.1) (df k x X)
    exact T.trans (B.rimValue k x.val x.property (Dsrc k x X)).symm
  have coverC (x : K) (X : 0<u x) : ∃ i,x∈(C i).source := by
    obtain ⟨i,I⟩ := B.coreCover x.val x.property X
    use i
    rw [cs i]
    exact ⟨I,x.property,X⟩
  have coverD (x : K) (X : u x=0) : ∃ k,x∈(D k).source := by
    obtain ⟨k,H⟩ := B.rimCover x.val x.property X
    use k
    rw [ds k]
    exact H
  have cc (i k : I) : ContDiffOn ℝ ∞ ((C k)∘(C i).symm)
      {y|y∈(C i).target∧(C i).symm y∈(C k).source} := by
    have hread (y) (Y : y∈(C i).target∧(C i).symm y∈(C k).source) :
        ((C i).symm y).val = (e i).symm y := cg i y Y.1
    refine ((B.smooth (.inl i) (.inl k)).mono ?_).congr ?_
    · intro y Y
      change y∈(e i).target∧(e i).symm y∈(e k).source
      exact ⟨Ctgt i y Y.1,(hread y Y) ▸ (Csrc k _ Y.2).1⟩
    · intro y Y
      change C k ((C i).symm y)=e k ((e i).symm y)
      rw [cf k _ Y.2,hread y Y]
  have cd (i : I) (k : J) : ContDiffOn ℝ ∞ (V∘D k∘(C i).symm)
      {y|y∈(C i).target∧(C i).symm y∈(D k).source} := by
    refine ((B.smooth (.inl i) (.inr k)).mono ?_).congr ?_
    · intro y Y
      change y∈(e i).target∧(e i).symm y∈(j k).source
      exact ⟨Ctgt i y Y.1,(cg i y Y.1) ▸ (Dsrc k _ Y.2)⟩
    · intro y Y
      change V (D k ((C i).symm y))=j k ((e i).symm y)
      rw [df k _ Y.2,cg i y Y.1]
  have dc (k : J) (i : I) : ContDiffOn ℝ ∞ ((C i)∘(D k).symm∘actualFillingNonnegativeRadialRepack)
      {y | 0<y.1 ∧ actualFillingNonnegativeRadialRepack y∈(D k).target ∧
        (D k).symm (actualFillingNonnegativeRadialRepack y)∈(C i).source} := by
    have vr (y : ℝ×E) (Y : 0<y.1) : V (actualFillingNonnegativeRadialRepack y)=y :=
      Prod.ext (max_eq_right Y.le) rfl
    refine ((B.smooth (.inr k) (.inl i)).mono ?_).congr ?_
    · intro y Y
      change y∈(j k).target∧(j k).symm y∈(e i).source
      have Z := Dtgt k _ Y.2.1
      have W := dg k _ Y.2.1
      rw [vr y Y.1] at Z W
      exact ⟨Z,W ▸ (Csrc i _ Y.2.2).1⟩
    · intro y Y
      change C i ((D k).symm (actualFillingNonnegativeRadialRepack y))=e i ((j k).symm y)
      rw [cf i _ Y.2.2,dg k _ Y.2.1,vr y Y.1]
  have angles (k l : J) : ∃ (f : E→E) (O : Set E),ContDiffOn ℝ ∞ f O ∧
      ∀ x∈(D k).source∩(D l).source,((D k) x).2∈O∧((D l) x).2=f ((D k x).2) := by
    obtain ⟨f,O,H,U⟩ := B.angles k l
    refine ⟨f,O,H,?_⟩
    intro x X
    have u := U x.val ⟨Dsrc k x X.1,Dsrc l x X.2⟩
    change (j k x.val).2∈O∧(j l x.val).2=f (j k x.val).2 at u
    have kx := congrArg (fun p : ℝ×E=>p.2) (df k x X.1)
    have lx := congrArg (fun p : ℝ×E=>p.2) (df l x X.2)
    change (D k x).2=(j k x.val).2 at kx
    change (D l x).2=(j l x.val).2 at lx
    rw [kx,lx]
    exact u
  let A : ActualFillingOriginalInteriorAndTerminalCharts u I J E := {
    dcont := dC.comp continuous_subtype_val, dnonneg := fun x=>d₀ x.val x.property,
    core := C, terminal := D, core_pos := pos, terminal_read := read,
    cover_pos:=coverC,cover_zero:=coverD,core_change:=cc,native_to_terminal:=cd,
    terminal_to_native:=dc,terminal_angle:=angles }
  letI : CompactSpace K := isCompact_iff_compactSpace.mp kc
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp kn
  exact ⟨A,(fun i=>⟨cs i,ct i⟩),cf,df,A.originalDoubleClosedConnectedSmooth ⟨x₀,h₀⟩⟩


/-- One genuine, disjoint, finite roster of the original product
ends on Q produces the identity double at *all* later native
cuts. Its cutoff radii are the original radii, not new levels
selected by an atlas. Its whole terminal set is indexed injectively
by the original angular spaces, and the signed chart flips exactly
the original two copies of each such label. -/
theorem c30rTod5_the_original_full_product_roster_gives_the_same_closed_double_with_all_exact_old_chart_sources_and_targets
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
        (∀ i,
          (A.core i).source=Subtype.val ⁻¹' ((f i).source∩{x:Q|x∈K∧0<d x}) ∧
          (A.core i).target=(f i).target∩(f i).symm ⁻¹' {x:Q|x∈K∧0<d x}) ∧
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
  obtain ⟨A,restriction,core,terminal,H⟩ :=
    B.produces_same_closed_double_with_the_exact_original_chart_restrictions dC (fun x _=>(dr x).1) kc kn jo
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
  exact ⟨d,p,v,dC,kc,kn,vn,(fun i x=>(pe i x).trans (vread i x)), A,rim,inj,seq,fun l=>⟨qe l,qr l⟩,copies,restriction,core,terminal,H⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_full_product_roster_gives_the_same_closed_double_with_all_exact_old_chart_sources_and_targets
