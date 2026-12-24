import C30RTod5WholeCofinalPhysicalDoubleWithExactNativeChartsR2
import C30RTod5TheActualMarkedTruncationBuildsItsOwnClosedShellRosterFromTheFullPhysicalRadialGapR3

namespace EMClassification.Tod4
open Set Function Filter
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

/-- Keep the existing, kernel-checked ambient construction of the
old-coordinate interior. Retain one additional datum for each half
chart: its *entire* actual source and target. This allows the same
ambient labelled rooms to cover thick model shells, rather than
merely covering the terminal rims. -/
theorem C30RTod5ActualAmbientCutAtlas.the_same_double_atlas_keeps_every_actual_terminal_chart_domain
    {Q E T : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set Q} {d : Q → ℝ}
    (B : C30RTod5ActualAmbientCutAtlas (I:=Q) (J:=T) (E:=E) K d)
    (dC : Continuous d) (d₀ : ∀ x∈K,0≤d x) (Kc : IsCompact K) (Kn : IsConnected K)
    (seam : ∃ q : K,d q.val=0) :
    let u (q : K) := d q.val
    let V (z : Ici (0:ℝ)×E) : ℝ×E := (z.1.val,z.2)
    ∃ A : ActualFillingOriginalInteriorAndTerminalCharts u Q T E,
      (∀ p,(A.core p).source=Subtype.val ⁻¹' ((B.chart (.inl p)).source∩{x:Q|x∈K∧0<d x})) ∧
      (∀ p q,q∈(A.core p).source → A.core p q=B.chart (.inl p) q.val) ∧
      (∀ j,(A.terminal j).source=Subtype.val ⁻¹' (B.chart (.inr j)).source) ∧
      (∀ j,(A.terminal j).target=V ⁻¹' (B.chart (.inr j)).target) ∧
      ∀ j q,q∈(A.terminal j).source → V (A.terminal j q)=B.chart (.inr j) q.val := by
  classical
  intro u V
  obtain ⟨A,AS,AF,_,_⟩ :=
    B.produces_same_closed_double_with_the_exact_original_chart_restrictions dC d₀ Kc Kn seam
  obtain ⟨q₀,h₀⟩ := seam
  let C := A.core
  let W (p : Q) := B.chart (.inl p)
  let J (j : T) := B.chart (.inr j)
  have cS (p : Q) (q : K) (Q : q∈(C p).source) : q.val∈(W p).source := by
    change q∈(A.core p).source at Q
    rw [(AS p).1] at Q
    exact Q.1
  have cT (p : Q) (z : ℝ×E) (Z : z∈(C p).target) : z∈(W p).target := by
    change z∈(A.core p).target at Z
    rw [(AS p).2] at Z
    exact Z.1
  have cI (p : Q) (z : ℝ×E) (Z : z∈(C p).target) : ((C p).symm z).val=(W p).symm z := by
    let q := (C p).symm z
    have Q : q∈(C p).source := (C p).map_target Z
    calc
      q.val = (W p).symm (W p q.val) := ((W p).left_inv (cS p q Q)).symm
      _ = (W p).symm (C p q) := congrArg (W p).symm (AF p q Q).symm
      _ = (W p).symm z := congrArg (W p).symm ((C p).right_inv Z)
  have half (j : T) : ∃ D : OpenPartialHomeomorph K (Ici (0:ℝ)×E),
      D.source=Subtype.val ⁻¹' (J j).source ∧ D.target=V ⁻¹' (J j).target ∧
      (∀ q∈D.source,V (D q)=J j q.val) ∧
      ∀ z∈D.target,(D.symm z).val=(J j).symm (V z) := by
    obtain ⟨D,S,P,F,I,_⟩ := c30rTod5_the_actual_physical_cut_has_its_own_half_chart_and_its_same_signed_double_chart
      K q₀ (J j) u (fun q=>d₀ q.val q.property) (B.rimCut j)
      (fun q Q=>B.rimValue j q.val q.property Q)
    exact ⟨D,S,P,F,I⟩
  choose D DS DT DF DI using half
  have dS (j : T) (q : K) (Q : q∈(D j).source) : q.val∈(J j).source := by
    rwa [DS j] at Q
  have dT (j : T) (z : Ici (0:ℝ)×E) (Z : z∈(D j).target) : V z∈(J j).target := by
    rwa [DT j] at Z
  let L : ActualFillingOriginalInteriorAndTerminalCharts u Q T E :=
    { dcont := A.dcont
      dnonneg := A.dnonneg
      core := C
      terminal := D
      core_pos := A.core_pos
      terminal_read := fun j q Q=>(congrArg Prod.fst (DF j q Q)).trans
        (B.rimValue j q.val q.property (dS j q Q)).symm
      cover_pos := A.cover_pos
      cover_zero := fun q Z=>by
        obtain ⟨j,H⟩ := B.rimCover q.val q.property Z
        exact ⟨j,by rw [DS j]; exact H⟩
      core_change := A.core_change
      native_to_terminal := fun p j=>by
        have sub (z : ℝ×E) (Z : z∈{v|v∈(C p).target∧(C p).symm v∈(D j).source}) :
            z∈(W p).target∧(W p).symm z∈(J j).source :=
          ⟨cT p z Z.1,(cI p z Z.1) ▸ dS j ((C p).symm z) Z.2⟩
        refine ((B.smooth (.inl p) (.inr j)).mono sub).congr ?_
        intro z Z
        change V (D j ((C p).symm z))=J j ((W p).symm z)
        rw [DF j _ Z.2,cI p z Z.1]
      terminal_to_native := fun j p=>by
        let R := {z : ℝ×E|0<z.1∧actualFillingNonnegativeRadialRepack z∈(D j).target∧
          (D j).symm (actualFillingNonnegativeRadialRepack z)∈(C p).source}
        have h (z : ℝ×E) (Z : z∈R) : V (actualFillingNonnegativeRadialRepack z)=z := by
          apply Prod.ext
          · change max 0 z.1=z.1
            exact max_eq_right Z.1.le
          · rfl
        have sub (z : ℝ×E) (Z : z∈R) : z∈(J j).target∧(J j).symm z∈(W p).source := by
          have H := dT j _ Z.2.1
          have F := DI j _ Z.2.1
          rw [h z Z] at H F
          exact ⟨H,F ▸ cS p ((D j).symm (actualFillingNonnegativeRadialRepack z)) Z.2.2⟩
        refine ((B.smooth (.inr j) (.inl p)).mono sub).congr ?_
        intro z Z
        change C p ((D j).symm (actualFillingNonnegativeRadialRepack z))=W p ((J j).symm z)
        rw [AF p _ Z.2.2,DI j _ Z.2.1,h z Z]
      terminal_angle := fun j k=>by
        obtain ⟨f,O,F,H⟩ := B.angles j k
        refine ⟨f,O,F,?_⟩
        intro q Q
        have rr := H q.val ⟨dS j q Q.1,dS k q Q.2⟩
        have eqj := congrArg Prod.snd (DF j q Q.1)
        have eqk := congrArg Prod.snd (DF k q Q.2)
        change (D j q).2=(J j q.val).2 at eqj
        change (D k q).2=(J k q.val).2 at eqk
        rw [eqj,eqk]
        exact rr }
  exact ⟨L,fun p=>(AS p).1,AF,DS,DT,DF⟩


/-- From the same radius, the same ambient atlas, and authentic labelled
open rooms of the prescribed width, select the original double atlas
and its closed shell roster together. Every shell lies in this actual
atlas, two different physical ends keep disjoint ownership, and the
original native core chart is recovered without further chart choices. -/
theorem C30RTod5SamePhysicalCutRadius.actual_atlas_and_shells_are_generated_together
    {Q N T E : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q] [Fintype N]
    {Y : N → Type*} [∀ i,TopologicalSpace (Y i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : ∀ l,OpenPartialHomeomorph Q (ℝ×Y l)} {c : N → ℝ} {φ : N → ℝ → ℝ}
    (X : C30RTod5SamePhysicalCutRadius e c φ)
    (B : C30RTod5ActualAmbientCutAtlas (I:=Q) (J:=T) (E:=E)
      (c30rTod5SameOriginalCut e c) X.radius)
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (label : T → N) (b lo hi top : N → ℝ)
    (lo₀ : ∀ l,0<lo l) (lohi : ∀ l,lo l<hi l) (hit : ∀ l,hi l<top l) (t1 : ∀ l,top l<1)
    (cl : ∀ l,IsClosed {q : Q | q∈(e l).source∧b l≤(e l q).1})
    (anti : ∀ l,StrictAnti (φ l)) (deep : ∀ l,1≤φ l (b l))
    (apart : Pairwise (Disjoint on (fun l=>(e l).source)))
    (room : ∀ l q,q∈(e l).source → φ l ((e l q).1)<top l →
      ∃ j,label j=l∧q∈(B.chart (.inr j)).source) :
    let K := c30rTod5SameOriginalCut e c
    let u (q : K) := X.radius q.val
    ∃ A : ActualFillingOriginalInteriorAndTerminalCharts u Q T E,
    ∃ R : C30RTod5ActualSameTruncationShellRoster A L N,
      R.label=label ∧
      (∀ l,R.side l=Subtype.val ⁻¹' (e l).source) ∧
      (∀ l (q : K),q∈R.side l → u q<R.hiOpen l → b l<(e l q.val).1) ∧
      (∀ p,(A.core p).source=Subtype.val ⁻¹' ((B.chart (.inl p)).source∩{x:Q|x∈K∧0<X.radius x})) ∧
      (∀ p q,q∈(A.core p).source → A.core p q=B.chart (.inl p) q.val) ∧
      ∀ j q,q∈(A.terminal j).source →
        ((A.terminal j q).1.val,(A.terminal j q).2)=B.chart (.inr j) q.val := by
  intro K u
  obtain ⟨A,AS,AF,DS,_,DF⟩ :=
    B.the_same_double_atlas_keeps_every_actual_terminal_chart_domain
      X.continuousRadius (fun q _=>(X.rangeRadius q).1) X.compactCut X.connectedCut X.nonemptyRim
  have rooms (l : N) (q : K) (Q : q.val∈(e l).source) (H : φ l ((e l q.val).1)<top l) :
      ∃ j,label j=l∧q∈(A.terminal j).source := by
    obtain ⟨j,L,J⟩ := room l q.val Q H
    exact ⟨j,L,by rw [DS j]; exact J⟩
  let R := X.toActualShellRoster A L label b lo hi top lo₀ lohi hit t1 cl anti deep apart rooms
  have depth (l : N) (q : K) (Q : q∈R.side l) (B : u q<R.hiOpen l) :
      b l<(e l q.val).1 := by
    change q.val∈(e l).source at Q
    change X.radius q.val<top l at B
    by_contra! h
    have M : 1≤φ l ((e l q.val).1) := (deep l).trans ((anti l).antitone h)
    rw [X.exactClippedRadius l q.val Q,min_eq_left (M.trans (le_max_right _ _))] at B
    exact not_lt_of_ge (t1 l).le B
  exact ⟨A,R,rfl,fun _=>rfl,depth,AS,AF,DF⟩


/-- Instantiate the one signed atlas and physical shell roster
directly from the original full product end book. In particular
the condition that each sufficiently deep shell point belongs
to a terminal chart follows from the angular cover and the exact
physical radial gap, not a separate shell-chart coverage input. -/
theorem c30rTod5_the_one_actual_log_product_roster_builds_the_own_physical_cut_atlas_and_model_shells
    {Q I E : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [PreconnectedSpace Q] [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : I → Type*} [∀ i,TopologicalSpace (Y i)] [∀ i,CompactSpace (Y i)] {J : I → Type*}
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i))
    (a b c : I → ℝ) (ab : ∀ i,a i<b i) (bc : ∀ i,b i<c i)
    (target : ∀ i,(e i).target=Ioi (a i)×ˢ(univ : Set (Y i)))
    (apart : Pairwise (Disjoint on (fun i=>(e i).source)))
    (closed : ∀ i,IsClosed {x:Q|x∈(e i).source∧b i≤(e i x).1})
    (old : Set Q) (compact : IsCompact old)
    (exhaust : ∀ x,x∈old∨∃ i,x∈(e i).source∧b i≤(e i x).1)
    (outer : I → Bool) (θ : ∀ i,J i → OpenPartialHomeomorph (Y i) E)
    (θcov : ∀ i y,∃ j,y∈(θ i j).source)
    (θdiff : ∀ i (j k : J i),ContDiffOn ℝ ∞ ((θ i k)∘(θ i j).symm)
      {z|z∈(θ i j).target∧(θ i j).symm z∈(θ i k).source})
    (f : Q → OpenPartialHomeomorph Q (ℝ×E)) (fc : ∀ x,x∈(f x).source)
    (coupled : ∀ p : I → OpenPartialHomeomorph ℝ ℝ,
      (∀ i,ContDiff ℝ ∞ (p i)∧ContDiffOn ℝ ∞ (p i).symm (p i).target) →
      let g : (Q⊕(Σ i,J i)) → OpenPartialHomeomorph Q (ℝ×E) :=
        fun j=>j.elim f (c30rTod5PhysicalRimChart e p θ)
      ∀ i k,ContDiffOn ℝ ∞ ((g k)∘(g i).symm) {z|z∈(g i).target∧(g i).symm z∈(g k).source})
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (lo hi top : I → ℝ)
    (lo₀ : ∀ i,0<lo i) (lohi : ∀ i,lo i<hi i) (hit : ∀ i,hi i<top i) (top1 : ∀ i,top i<1)
    (i₀ : I) (y₀ : Y i₀) :
    let K := c30rTod5SameOriginalCut e c
    ∃ (φ : I → ℝ → ℝ) (p : I → OpenPartialHomeomorph ℝ ℝ) (v : I → ℝ)
      (X : C30RTod5SamePhysicalCutRadius e c φ),
      (∀ i,v i≠0) ∧
      (∀ i x,let s : ℝ := if outer i then 1 else -1
        p i x=v i*(Real.exp (s*x)-Real.exp (s*c i))) ∧
    ∃ A : ActualFillingOriginalInteriorAndTerminalCharts (X.radius ∘ (Subtype.val : K → Q)) Q (Σ i,J i) E,
    ∃ R : C30RTod5ActualSameTruncationShellRoster A L I,
      R.label=Sigma.fst ∧ (∀ l,R.side l=Subtype.val ⁻¹' (e l).source) ∧
      (∀ l (q : K),q∈R.side l → X.radius q.val<R.hiOpen l → b l<(e l q.val).1) ∧
      (∀ x,(A.core x).source=Subtype.val ⁻¹' ((f x).source∩{q:Q|q∈K∧0<X.radius q})) ∧
      (∀ x q,q∈(A.core x).source → A.core x q=f x q.val) ∧
      ∀ j q,q∈(A.terminal j).source →
        ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val := by
  classical
  intro K
  choose φ v p φC φA φ0 φ1 v0 φRead pSrc pEq pc pSmall pDiff pInv using fun i=>
    c30rTod5_real_exponential_depth_gives_a_genuine_smooth_physical_gap_chart (outer i) (b i) (c i) (bc i)
  obtain ⟨X⟩ := c30rTod5_all_actual_product_ends_make_their_own_fully_clipped_original_cut_radius
    e a b c ab bc target apart closed old compact exhaust φ φC φA φ0 (fun i=>(φ1 i).ge) i₀ y₀
  have exactGap (l : I) (q : Q) (Lq : q∈(e l).source) (s : φ l ((e l q).1)∈Icc (0:ℝ) 1) :
      X.radius q=φ l ((e l q).1) := by
    rw [X.exactClippedRadius l q Lq,max_eq_right s.1,min_eq_right s.2]
  let B : C30RTod5ActualAmbientCutAtlas (I:=Q) (J:=Σ i,J i) (E:=E) K X.radius :=
    c30rTod5TheRealProductEndAtlasPaysTheWholeAmbientCutAtlas
      e b c bc apart closed X.radius (fun q=>(X.rangeRadius q).1)
      φ φA φ0 exactGap p pc (fun l q Q=>⟨pEq l q,pSmall l q Q⟩)
      θ θcov θdiff f fc (coupled p (fun i=>⟨pDiff i,pInv i⟩)) X.zeroSection
  have room (l : I) (q : Q) (Lq : q∈(e l).source) (gap : φ l ((e l q).1)<top l) :
      ∃ j : Σ i,J i,j.1=l∧q∈(B.chart (.inr j)).source := by
    have h : b l<(e l q).1 := by
      by_contra! h
      have m : 1≤φ l ((e l q).1) := (φ1 l).ge.trans ((φA l).antitone h)
      exact not_le_of_gt (gap.trans (top1 l)) m
    obtain ⟨k,Kq⟩ := θcov l ((e l q).2)
    refine ⟨⟨l,k⟩,rfl,?_⟩
    change q∈(c30rTod5PhysicalRimChart e p θ ⟨l,k⟩).source
    have ph : (e l q).1∈(p l).source := by rw [pSrc l]; exact h
    exact ⟨Lq,ph,Kq⟩
  obtain ⟨A,R,lab,side,depth,AS,AF,TF⟩ :=
    X.actual_atlas_and_shells_are_generated_together B L Sigma.fst b lo hi top lo₀ lohi hit top1
      closed φA (fun i=>(φ1 i).ge) apart room
  refine ⟨φ,p,v,X,v0,?_,A,R,lab,side,depth,AS,AF,TF⟩
  intro i x
  rw [pEq i x,φRead i x]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_one_actual_log_product_roster_builds_the_own_physical_cut_atlas_and_model_shells
#print axioms EMClassification.Tod4.C30RTod5ActualAmbientCutAtlas.the_same_double_atlas_keeps_every_actual_terminal_chart_domain
#print axioms EMClassification.Tod4.C30RTod5SamePhysicalCutRadius.actual_atlas_and_shells_are_generated_together
