import C30RTod5TheWholeActualPhysicalGapInverseWritesOneSmoothSignedMaterialBandWithItsExactAngularReaderR4

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

/-- Every whole finite connector is an actual signed material room
of the compact filling. A single radius strictly outside the switch
on each end marks two copies of the same original rim. Removing the
open portions between these rims gives a compact retained original
core, and its two pages together with these closed bands cover the
entire filled manifold. The same readout identifies the outer radial
line at any marked rim angle. -/
theorem c30rTod5_the_same_signed_material_band_joins_two_literal_original_rims_and_covers_every_point_outside_the_compact_retained_core
    {Q I E : Type*} [TopologicalSpace Q] [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : I→Type*} [∀ i,TopologicalSpace (Y i)] [∀ i,ChartedSpace E (Y i)] {J : I→Type*}
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i)) (a b c : I→ℝ) (ab : ∀ i,a i<b i) (bc : ∀ i,b i<c i)
    (target : ∀ i,(e i).target=Ioi (a i)×ˢ(univ : Set (Y i)))
    (apart : Pairwise (Disjoint on (fun i=>(e i).source)))
    (φ : I→ℝ→ℝ) (p : I→OpenPartialHomeomorph ℝ ℝ)
    (price : ∀ i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c i)=0 ∧ φ i (b i)=1 ∧
      (p i).source=Ioi (b i) ∧ (∀ x,p i x=φ i x))
    (X : C30RTod5SamePhysicalCutRadius e c φ)
    (θ : ∀ i,J i→OpenPartialHomeomorph (Y i) E)
    (θcov : ∀ i y,∃ j,y∈(θ i j).source)
    (θS : ∀ i j,ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (θ i j) (θ i j).source)
    (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (A : ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius∘(Subtype.val : c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) E)
    (R : C30RTod5ActualSameTruncationShellRoster A L I)
    (side : ∀ i,R.side i=Subtype.val ⁻¹' (e i).source)
    (src : ∀ j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read : ∀ j x,x∈(A.terminal j).source→
      ((A.terminal j x).1.val,(A.terminal j x).2)=c30rTod5PhysicalRimChart e p θ j x.val)
    (ρ : I→ℝ) (hi : ∀ i,R.hi i<ρ i) (upper : ∀ i,ρ i<1) :
    let K := c30rTod5SameOriginalCut e c
    let d := X.radius∘(Subtype.val : K→Q)
    let C := A.closedWrittenDoubleCover.repackNative L
    letI : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
    ∃ (U : Set K) (G : ∀ i,ℝ×Y i→ActualFillingDouble d) (O : ∀ i,Opens (ℝ×Y i)),
      U=(⋃ i,{q | q∈R.side i ∧ d q<ρ i})ᶜ ∧ IsCompact U ∧ U⊆R.baseClosedᶜ ∧
      (∀ i, Icc (0:ℝ) 1×ˢ(univ : Set (Y i))⊆O i ∧
        ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ (G i) (O i)) ∧
      (∀ i z,z∈O i→(G i z).val.1=ρ i*(1-2*z.1) ∧ (G i z).val.2∈R.side i ∧
        (G i z).val.2.val=(e i).symm ((p i).symm |ρ i*(1-2*z.1)|,z.2)) ∧
      (∀ i j z,z∈O i→z.2∈(θ i j).source→
        let k : ActualFillingWrittenDoubleIndex Q (Σ i,J i) := .inr ⟨i,j⟩
        G i z∈(C.chart k).source ∧ (C.chart k) (G i z)=L (ρ i*(1-2*z.1),θ i j z.2)) ∧
      (∀ i y,(G i (0,y)).val.2∈U ∧ (G i (1,y)).val.2=(G i (0,y)).val.2) ∧
      (∀ i q,q∈R.side i→d q=ρ i→
        let y := (e i q.val).2
        G i (0,y)=actualFillingDoubleIncl d true q ∧ G i (1,y)=actualFillingDoubleIncl d false q) ∧
      ∀ x : ActualFillingDouble d,x.val.2∈U ∨
        ∃ (i : I) (z : ℝ×Y i),z.1∈Icc (0:ℝ) 1 ∧ G i z=x := by
  classical
  intro K d C
  letI : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
  letI : CompactSpace K := isCompact_iff_compactSpace.mp X.compactCut
  let U : Set K := (⋃ i,{q : K | q∈R.side i ∧ d q<ρ i})ᶜ
  have UC : IsCompact U :=
    (isOpen_iUnion (fun i=>(R.sideOpen i).inter (isOpen_lt A.dcont continuous_const))).isClosed_compl.isCompact
  have keep : U⊆R.baseClosedᶜ := by
    intro q Q Z
    obtain ⟨i,I⟩ := mem_iUnion.mp Z
    exact Q (mem_iUnion.mpr ⟨i,I.1,I.2.trans_lt (hi i)⟩)
  have rp (i : I) : 0<ρ i := ((R.loPositive i).trans (R.loLtHi i)).trans (hi i)
  obtain ⟨D,DS,DR,DT,DI⟩ :=
    c30rTod5_the_true_physical_cut_and_exact_angle_domains_give_one_whole_smooth_signed_material_band_per_original_end
      e a b c ab bc target apart φ p price X θ θcov θS L A src read
  have loc (i : I) (z : ℝ×Y i) (zI : |z.1|<1) : (D i z).val.2∈R.side i := by
    obtain ⟨j,Jz⟩ := θcov i z.2
    have good := (DT i j z zI Jz).1
    change D i z∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr ⟨i,j⟩)).source at good
    rw [A.closedWrittenDoubleCover.repackNativeChart_source] at good
    change (D i z).val.2∈(A.terminal ⟨i,j⟩).source at good
    rw [src] at good
    let q := (D i z).val.2.val
    change q∈(e i).source ∧ (e i q).1∈(p i).source ∧ (e i q).2∈(θ i j).source at good
    rw [side i]
    exact good.1
  let κ (i : I) (r : ℝ) := ρ i*(1-2*r)
  let P (i : I) (z : ℝ×Y i) : ℝ×Y i := (κ i z.1,z.2)
  have PT (i : I) : ContMDiff (RModel.prod (𝓘(ℝ,E))) (RModel.prod (𝓘(ℝ,E))) ∞ (P i) := by
    have k : ContMDiff RModel RModel ∞ (κ i) := contMDiff_iff_contDiff.mpr (by unfold κ; fun_prop)
    exact (k.comp contMDiff_fst).prodMk contMDiff_snd
  let O (i : I) : Opens (ℝ×Y i) :=
    ⟨P i ⁻¹' {z | |z.1|<1},(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).preimage
      (PT i).continuous⟩
  have inO (i : I) (z : ℝ×Y i) (Rz : z.1∈Icc (0:ℝ) 1) : z∈O i := by
    change |ρ i*(1-2*z.1)|<1
    have Az : |1-2*z.1|≤1 := abs_le.mpr ⟨by linarith only [Rz.2],by linarith only [Rz.1]⟩
    rw [abs_mul,abs_of_pos (rp i)]
    exact (show ρ i*|1-2*z.1|≤ρ i by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left Az (rp i).le).trans_lt (upper i)
  let G (i : I) := D i ∘ P i
  have param (i : I) (z : ℝ×Y i) (Zu : z∈O i) :
      (G i z).val.1=κ i z.1 ∧ (G i z).val.2∈R.side i ∧
      (G i z).val.2.val=(e i).symm ((p i).symm |κ i z.1|,z.2) :=
    ⟨(DR i (P i z) Zu).1,loc i (P i z) Zu,(DR i (P i z) Zu).2⟩
  have zero (i : I) (y : Y i) : (0,y)∈O i := inO i _ ⟨le_rfl,zero_le_one⟩
  have one (i : I) (y : Y i) : (1,y)∈O i := inO i _ ⟨zero_le_one,le_rfl⟩
  have κ₀ (i : I) : κ i 0=ρ i := by unfold κ; ring
  have κ₁ (i : I) : κ i 1= -ρ i := by unfold κ; ring
  refine ⟨U,G,O,rfl,UC,keep,?_,param,?_,?_,?_,?_⟩
  · intro i
    exact ⟨fun z Z=>inO i z Z.1,(DS i).comp (PT i).contMDiffOn (fun _ Y=>Y)⟩
  · intro i j z Z Jz
    exact DT i j (P i z) Z Jz
  · intro i y
    obtain ⟨r,J,Rd⟩ := param i (0,y) (zero i y)
    obtain ⟨r',J',Rd'⟩ := param i (1,y) (one i y)
    have rD : d (G i (0,y)).val.2=ρ i := by
      rw [←actualFillingDouble_abs_coordinate d A.dnonneg (G i (0,y)),r,κ₀,abs_of_pos (rp i)]
    refine ⟨?_,Subtype.ext ?_⟩
    · intro B
      obtain ⟨j,B⟩ := mem_iUnion.mp B
      have eq : i=j := by
        by_contra N
        exact Set.disjoint_left.mp (R.sideDisjoint N) J B.1
      subst j
      exact (not_lt_of_ge rD.ge) B.2
    · rw [Rd',Rd,κ₀,κ₁,abs_neg]
  · intro i q Q Rq y
    have Q' : q.val∈(e i).source := by rw [side i] at Q; exact Q
    let t := actualFillingDoubleIncl d true q
    let f := actualFillingDoubleIncl d false q
    have ht : |t.val.1|<1 := by
      rw [actualFillingDouble_abs_coordinate d A.dnonneg t]
      change d q<1
      rw [Rq]
      exact upper i
    have hf : |f.val.1|<1 := by
      rw [actualFillingDouble_abs_coordinate d A.dnonneg f]
      change d q<1
      rw [Rq]
      exact upper i
    have t₀ : P i (0,y)=(t.val.1,(e i t.val.2.val).2) := by
      apply Prod.ext
      · change κ i 0=d q
        exact (κ₀ i).trans Rq.symm
      · rfl
    have f₁ : P i (1,y)=(f.val.1,(e i f.val.2.val).2) := by
      apply Prod.ext
      · change κ i 1= -d q
        rw [κ₁,Rq]
      · rfl
    change D i (P i (0,y))=t ∧ D i (P i (1,y))=f
    rw [t₀,f₁]
    exact ⟨DI i t Q' ht,DI i f Q' hf⟩
  · intro x
    by_cases u : x.val.2∈U
    · exact Or.inl u
    have W : x.val.2∈⋃ i,{q : K | q∈R.side i ∧ d q<ρ i} := not_not.mp u
    obtain ⟨i,I⟩ := mem_iUnion.mp W
    have I' : x.val.2.val∈(e i).source := by
      have H := I.1
      rw [side i] at H
      exact H
    have r : |x.val.1|<ρ i :=
      (actualFillingDouble_abs_coordinate d A.dnonneg x).trans_lt I.2
    let ℓ := (ρ i-x.val.1)/(2*ρ i)
    have dn : 0<2*ρ i := mul_pos (by norm_num) (rp i)
    have rI : ℓ∈Icc (0:ℝ) 1 := by
      have p := abs_lt.mp r
      refine ⟨div_nonneg (sub_nonneg.mpr p.2.le) dn.le,(div_le_iff₀ dn).mpr ?_⟩
      linarith only [p.1]
    have eq : κ i ℓ=x.val.1 := by
      unfold κ ℓ
      field_simp [(rp i).ne']
      <;> ring
    let z : ℝ×Y i := (ℓ,(e i x.val.2.val).2)
    refine Or.inr ⟨i,z,rI,?_⟩
    change D i (κ i ℓ,(e i x.val.2.val).2)=x
    rw [eq]
    exact DI i x I' (r.trans (upper i))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_signed_material_band_joins_two_literal_original_rims_and_covers_every_point_outside_the_compact_retained_core
