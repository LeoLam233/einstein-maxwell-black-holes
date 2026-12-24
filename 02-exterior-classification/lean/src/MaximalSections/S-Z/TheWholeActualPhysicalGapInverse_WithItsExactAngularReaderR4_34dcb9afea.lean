import C30RTod5TheSameAmbientCutAtlasKeepsEveryWholeTerminalSourceForItsPhysicalShellRosterR5
import C30RTod5TheCanonicalOriginalOrbitCoreChartsSupplyTheirExactNativeFillingEntriesR3

namespace EMClassification.Tod4
open Set Function Filter TopologicalSpace
open scoped Topology ContDiff Manifold
noncomputable section

/-- The entire signed band is a real parametrized piece of the same
filled double. In the base the reader uses the absolute value of the
signed seam distance and the true inverse log chart. In the signed
double the coordinate is exactly the signed distance and the
original angle, so the resulting map is smooth also at the join.
The global angular reader is the old one on this entire physical
band; no additional band parametrization or extra signed room is
an input to the causal path construction. -/
theorem c30rTod5_the_true_physical_cut_and_exact_angle_domains_give_one_whole_smooth_signed_material_band_per_original_end
    {Q I E : Type*} [TopologicalSpace Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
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
    (src : ∀ j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read : ∀ j x,x∈(A.terminal j).source→
      ((A.terminal j x).1.val,(A.terminal j x).2)=c30rTod5PhysicalRimChart e p θ j x.val) :
    let K := c30rTod5SameOriginalCut e c
    let d := X.radius∘(Subtype.val : K→Q)
    let C := A.closedWrittenDoubleCover.repackNative L
    letI : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
    ∃ D : ∀ i,ℝ×Y i→ActualFillingDouble d,
      (∀ i,ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ (D i) {z | |z.1|<1}) ∧
      (∀ i z,|z.1|<1→(D i z).val.1=z.1 ∧
        (D i z).val.2.val=(e i).symm ((p i).symm |z.1|,z.2)) ∧
      (∀ i j z,|z.1|<1→z.2∈(θ i j).source→
        let k : ActualFillingWrittenDoubleIndex Q (Σ i,J i) := Sum.inr ⟨i,j⟩
        D i z∈(C.chart k).source ∧ (C.chart k) (D i z)=L (z.1,θ i j z.2)) ∧
      ∀ i (x : ActualFillingDouble d),x.val.2.val∈(e i).source→|x.val.1|<1→
        D i (x.val.1,(e i x.val.2.val).2)=x := by
  classical
  intro K d C
  letI : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
  letI : IsManifold CutModel ∞ (ActualFillingDouble d) := C.sameDoubleIsManifold d
  have pSrc (i : I) : (p i).source=Ioi (b i) := (price i).2.2.2.2.1
  have pEq (i : I) (z : ℝ) : p i z=φ i z := (price i).2.2.2.2.2 z
  have inv (i : I) (r : ℝ) (r₀ : 0≤r) (r₁ : r<1) :
      (p i).symm r∈Ioc (b i) (c i) ∧ p i ((p i).symm r)=r := by
    have range : -r∈Icc (-(φ i (b i))) (-(φ i (c i))) := by
      rw [(price i).2.2.1,(price i).2.2.2.1,neg_zero]
      exact ⟨neg_le_neg r₁.le,neg_nonpos.mpr r₀⟩
    obtain ⟨u,U,H⟩ := intermediate_value_Icc (bc i).le (price i).1.neg.continuousOn range
    have h : φ i u=r := neg_inj.mp H
    have B : b i<u := lt_of_le_of_ne U.1 (fun E=>by
      have equal : φ i (b i)=r := by rw [E]; exact h
      rw [(price i).2.2.2.1] at equal
      exact r₁.ne equal.symm)
    have source : u∈(p i).source := by rw [pSrc]; exact B
    have actual : p i u=r := (pEq i u).trans h
    rw [←actual,(p i).left_inv source]
    exact ⟨⟨B,U.2⟩,rfl⟩
  let r (i : I) (z : ℝ×Y i) := (p i).symm |z.1|
  let Q₀ (i : I) (z : ℝ×Y i) : Q := (e i).symm (r i z,z.2)
  have arg (i : I) (z : ℝ×Y i) (H : |z.1|<1) : (r i z,z.2)∈(e i).target := by
    rw [target i]
    exact ⟨(ab i).trans (inv i _ (abs_nonneg _) H).1.1,mem_univ _⟩
  have loc (i : I) (z : ℝ×Y i) (H : |z.1|<1) : Q₀ i z∈(e i).source :=
    (e i).map_target (arg i z H)
  have ej (i : I) (z : ℝ×Y i) (H : |z.1|<1) : e i (Q₀ i z)=(r i z,z.2) :=
    (e i).right_inv (arg i z H)
  have retain (i : I) (z : ℝ×Y i) (H : |z.1|<1) : Q₀ i z∈K := by
    intro F
    obtain ⟨j,S⟩ := mem_iUnion.mp F
    have ne : j=i := by
      by_contra N
      exact (Set.disjoint_left.mp (apart N)) S.1 (loc i z H)
    subst j
    have R : c i < (e i (Q₀ i z)).1 := S.2
    rw [ej i z H] at R
    exact (not_lt_of_ge (inv i _ (abs_nonneg _) H).1.2) R
  let q (i : I) (z : ℝ×Y i) (H : |z.1|<1) : K := ⟨Q₀ i z,retain i z H⟩
  have dRead (i : I) (z : ℝ×Y i) (H : |z.1|<1) : d (q i z H)=|z.1| := by
    change X.radius (Q₀ i z)=|z.1|
    rw [X.exactClippedRadius i _ (loc i z H),ej i z H]
    have act : φ i (r i z)=|z.1| := (pEq i (r i z)).symm.trans (inv i _ (abs_nonneg _) H).2
    rw [act,max_eq_right (abs_nonneg _),min_eq_right H.le]
  let P (i : I) (z : ℝ×Y i) (H : |z.1|<1) : ActualFillingDouble d := by
    refine ⟨(z.1,q i z H),?_⟩
    by_cases Z : 0≤z.1
    · refine ⟨(true,q i z H),?_⟩
      change (d (q i z H),q i z H)=(z.1,q i z H)
      rw [dRead i z H,abs_of_nonneg Z]
    · refine ⟨(false,q i z H),?_⟩
      change (-d (q i z H),q i z H)=(z.1,q i z H)
      rw [dRead i z H,abs_of_neg (lt_of_not_ge Z),neg_neg]
  let default : ActualFillingDouble d := actualFillingDoubleIncl d true (Classical.choose X.nonemptyRim)
  let D (i : I) (z : ℝ×Y i) : ActualFillingDouble d := if H : |z.1|<1 then P i z H else default
  have rr (i : I) (z : ℝ×Y i) (H : |z.1|<1) :
      D i z=P i z H := dif_pos H
  have tile (i : I) (j : J i) (z : ℝ×Y i) (H : |z.1|<1) (Θ : z.2∈(θ i j).source) :
      let k : ActualFillingWrittenDoubleIndex Q (Σ i,J i) := Sum.inr ⟨i,j⟩
      D i z∈(C.chart k).source ∧ (C.chart k) (D i z)=L (z.1,θ i j z.2) := by
    intro k
    rw [rr i z H]
    have pLoc : r i z∈(p i).source := by
      rw [pSrc]
      exact (inv i _ (abs_nonneg _) H).1.1
    have yLoc : q i z H∈(A.terminal ⟨i,j⟩).source := by
      rw [src]
      change Q₀ i z∈(c30rTod5PhysicalRimChart e p θ ⟨i,j⟩).source
      change Q₀ i z∈(e i).source ∧ (e i (Q₀ i z)).1∈(p i).source ∧ (e i (Q₀ i z)).2∈(θ i j).source
      rw [ej i z H]
      exact ⟨loc i z H,pLoc,Θ⟩
    have V := read ⟨i,j⟩ (q i z H) yLoc
    have ang : (A.terminal ⟨i,j⟩ (q i z H)).2=θ i j z.2 := by
      have v := congrArg Prod.snd V
      change (A.terminal ⟨i,j⟩ (q i z H)).2=θ i j (e i (Q₀ i z)).2 at v
      rw [ej i z H] at v
      exact v
    refine ⟨?_,?_⟩
    · change P i z H∈(A.closedWrittenDoubleCover.repackNativeChart L k).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L k]
      exact yLoc
    · change L (z.1,(A.terminal ⟨i,j⟩ (q i z H)).2)=L (z.1,θ i j z.2)
      rw [ang]
  refine ⟨D,?_,?_,tile,?_⟩
  · intro i z H
    obtain ⟨j,Θ⟩ := θcov i z.2
    let k : ActualFillingWrittenDoubleIndex Q (Σ i,J i) := Sum.inr ⟨i,j⟩
    let W (w : ℝ×Y i) := L (w.1,θ i j w.2)
    have M : C.chart k∈IsManifold.maximalAtlas CutModel ∞ (ActualFillingDouble d) :=
      IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞)
        (show C.chart k∈range C.chart from ⟨k,rfl⟩)
    have point := tile i j z H Θ
    have out : ContMDiffAt CutModel CutModel ∞ (C.chart k).symm (W z) := by
      change ContMDiffAt CutModel CutModel ∞ (C.chart k).symm (L (z.1,θ i j z.2))
      rw [←point.2]
      exact contMDiffAt_symm_of_mem_maximalAtlas M ((C.chart k).map_source point.1)
    have Pθ : ContMDiffAt (RModel.prod (𝓘(ℝ,E))) (𝓘(ℝ,E)) ∞ (fun w : ℝ×Y i=>θ i j w.2) z :=
      ((θS i j).contMDiffAt ((θ i j).open_source.mem_nhds Θ)).comp z contMDiff_snd.contMDiffAt
    have Pair : ContMDiffAt (RModel.prod (𝓘(ℝ,E))) (RModel.prod (𝓘(ℝ,E))) ∞
        (fun w : ℝ×Y i=>(w.1,θ i j w.2)) z := contMDiff_fst.contMDiffAt.prodMk Pθ
    have LS : ContMDiff (RModel.prod (𝓘(ℝ,E))) CutModel ∞ L := by
      change ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,E))) (𝓘(ℝ,SpaceModel)) ∞ L
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact L.contDiff.contMDiff
    have Wp : ContMDiffAt (RModel.prod (𝓘(ℝ,E))) CutModel ∞ W z :=
      LS.contMDiffAt.comp z Pair
    apply ((out.comp z Wp).congr_of_eventuallyEq ?_).contMDiffWithinAt
    have O : IsOpen {w : ℝ×Y i | |w.1|<1} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have angleOpen : IsOpen ((fun w : ℝ×Y i=>w.2) ⁻¹' (θ i j).source) :=
      (θ i j).open_source.preimage continuous_snd
    filter_upwards [O.mem_nhds H,angleOpen.mem_nhds Θ] with w W' ang
    obtain ⟨src,read⟩ := tile i j w W' ang
    change D i w=(C.chart k).symm (L (w.1,θ i j w.2))
    rw [←read]
    exact ((C.chart k).left_inv src).symm
  · intro i z H
    rw [rr i z H]
    exact ⟨rfl,rfl⟩
  · intro i x XO H
    let w : ℝ×Y i := (x.val.1,(e i x.val.2.val).2)
    have r0 : x.val.2.val∈K := x.val.2.property
    have depth : (e i x.val.2.val).1≤c i := by
      apply le_of_not_gt
      intro r
      exact r0 (mem_iUnion.mpr ⟨i,XO,r⟩)
    let s := (e i x.val.2.val).1
    have G : 0≤φ i s := by rw [←(price i).2.2.1]; exact (price i).2.1.antitone depth
    have absRead : |x.val.1|=X.radius x.val.2.val := actualFillingDouble_abs_coordinate d A.dnonneg x
    have rE : |x.val.1|=φ i s := by
      have E := (absRead.trans (X.exactClippedRadius i x.val.2.val XO))
      change |x.val.1|=min 1 (max 0 (φ i s)) at E
      rw [max_eq_right G] at E
      have h : φ i s<1 := by
        by_contra! B
        rw [min_eq_left B] at E
        exact H.ne E
      exact E.trans (min_eq_right h.le)
    have sP : s∈(p i).source := by
      rw [pSrc]
      change b i<s
      have h : φ i s<1 := by rw [←rE]; exact H
      by_contra! B
      have m : 1≤φ i s := by
        rw [←(price i).2.2.2.1]
        exact (price i).2.1.antitone B
      exact (not_le_of_gt h) m
    have r : (p i).symm |x.val.1|=s := by
      rw [rE,←pEq i s,(p i).left_inv sP]
    have W : |w.1|<1 := H
    have Qsame : (q i w W).val=x.val.2.val := by
      change (e i).symm ((p i).symm |x.val.1|,(e i x.val.2.val).2)=x.val.2.val
      rw [r]
      exact (e i).left_inv XO
    have base : q i w W=x.val.2 := Subtype.ext Qsame
    change D i w=x
    rw [rr i w W]
    apply Subtype.ext
    exact Prod.ext rfl base

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_physical_cut_and_exact_angle_domains_give_one_whole_smooth_signed_material_band_per_original_end
