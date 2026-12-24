import C30RTod5TheActualHeterogeneousFillingBandsJoinTheOriginalCompactPagesWithTheSamePhysicalGapAndAngularReaders
import C30RTod5AnEarlierOriginalRimHasItsOwnSmoothLongRadiusAndTheVerySamePhysicalGapNearTheActualJoinR2
import C30RTod5EveryLiteralOriginalCompactTubeEntersBothActualNativeFillingCopiesInAllItsOwnChartsR3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

/-- The true compact fill's signed seam chart can be short, while an
actual connecting band must run from the fixed original causal rim to
its mirror. Beyond the seam chart the two pieces use the unchanged
original quotient atlas, not the clipped gap as a smooth coordinate.
They meet the short signed writer by the literal same radial scale. -/
theorem c30rTod5_the_long_actual_band_from_any_fixed_rim_has_one_smooth_writer_in_the_original_filled_double
    {Q I E : Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q][IsManifold CutModel ∞ Q]
    [Fintype I][NormedAddCommGroup E][NormedSpace ℝ E]
    {Y V : I→Type*}[∀i,TopologicalSpace (Y i)][∀i,NormedAddCommGroup (V i)][∀i,NormedSpace ℝ (V i)]
    [∀i,ChartedSpace (V i) (Y i)]{J:I→Type*}
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a b₀ b c:I→ℝ)
    (early:∀i,a i<b₀ i)(old:∀i,b₀ i<b i)(late:∀i,b i<c i)
    (target:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
    (invSmooth:∀i,ContMDiffOn (RModel.prod 𝓘(ℝ,V i)) CutModel ∞ (e i).symm (e i).target)
    (apart:Pairwise (Disjoint on (fun i=>(e i).source)))
    (φ:I→ℝ→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
    (price:∀i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c i)=0 ∧ φ i (b i)=1 ∧
      (p i).source=Ioi (b i) ∧ (∀x,p i x=φ i x))
    (P:∀i,C30RTod5PhysicalLongRadialBand (φ i) (p i) (b₀ i) (b i) (c i))
    (X:C30RTod5SamePhysicalCutRadius e c φ)
    (θ:∀i,J i→OpenPartialHomeomorph (Y i) E)
    (θcov:∀i y,∃ j,y∈(θ i j).source)
    (θS:∀i j,ContMDiffOn 𝓘(ℝ,V i) 𝓘(ℝ,E) ∞ (θ i j) (θ i j).source)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σi,J i) E)
    (start:∀j (q:c30rTod5SameOriginalCut e c),0<X.radius q.val→q.val∈(extChartAt CutModel j).source→q∈(A.core j).source)
    (native:∀j (q:c30rTod5SameOriginalCut e c),q∈(A.core j).source→
      q.val∈(extChartAt CutModel j).source ∧ L (A.core j q)=(extChartAt CutModel j) q.val)
    (src:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (rd:∀j x,x∈(A.terminal j).source→((A.terminal j x).1.val,(A.terminal j x).2)=c30rTod5PhysicalRimChart e p θ j x.val):
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:ChartedSpace SpaceModel (ActualFillingDouble d):=C.sameChartedSpace d
    ∃ D:∀i,ℝ×Y i→ActualFillingDouble d,
      (∀i,ContMDiffOn (RModel.prod 𝓘(ℝ,V i)) CutModel ∞ (D i) {z| |z.1|<1}) ∧
      ∀i z,|z.1|<1→
        (D i z).val.2.val=(e i).symm ((P i).extended.symm |z.1|,z.2) ∧
        (D i z).val.1=(if 0≤z.1 then 1 else -1)*min 1 ((P i).factor*|z.1|) :=by
  classical
  intro K d C
  letI:ChartedSpace SpaceModel (ActualFillingDouble d):=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ (ActualFillingDouble d):=C.sameDoubleIsManifold d
  letI:ChartedSpace SpaceModel (ActualFillingDouble (fun q:K=>X.radius q.val)):=
    show ChartedSpace SpaceModel (ActualFillingDouble d) from C.sameChartedSpace d
  obtain ⟨short,SmoothShort,ShortRead,_,_⟩:=
    c30rTod5_the_true_physical_cut_and_exact_angle_domains_give_one_whole_smooth_signed_material_band_per_original_end_in_its_own_native_angular_model
      e a b c (fun i=>(early i).trans (old i)) late target apart φ p price X θ θcov θS L A src rd
  let U:Set Q:={q|0<X.radius q}
  have Uo:IsOpen U:=isOpen_lt continuous_const X.continuousRadius
  have UK:U⊆K:=by
    intro q Q
    intro no
    obtain ⟨i,E,depth⟩:=mem_iUnion.mp no
    have f:φ i ((e i q).1)<0:=((price i).2.1 depth).trans_eq (price i).2.2.1
    have z:X.radius q=0:=by
      rw [X.exactClippedRadius i q E,max_eq_left f.le,min_eq_right zero_le_one]
    exact (ne_of_gt Q) z
  let x₀:K:=Classical.choose X.nonemptyRim
  choose page pgS pgRead _ pgSmooth using fun β=>
    c30rTod5_the_literal_unchanged_original_tube_is_smooth_in_both_signed_native_filling_copies
      K U Uo UK x₀ X.radius X.continuousRadius (fun _ z=>z) A L start native β
  let zed(i:I)(z:ℝ×Y i):ℝ:=(P i).extended.symm |z.1|
  let q(i:I)(z:ℝ×Y i):Q:=(e i).symm (zed i z,z.2)
  have eRead(i:I)(z:ℝ×Y i)(Z:|z.1|<1):
      (zed i z,z.2)∈(e i).target ∧ q i z∈(e i).source ∧ e i (q i z)=(zed i z,z.2):=by
    have H':(zed i z,z.2)∈(e i).target:=by
      rw [target i]
      exact ⟨(early i).trans ((P i).read _ ⟨abs_nonneg _,Z⟩).2.1.1,mem_univ _⟩
    exact ⟨H',(e i).map_target H',(e i).right_inv H'⟩
  have hitK(i:I)(z:ℝ×Y i)(Z:|z.1|<1):q i z∈K:=by
    intro no
    obtain ⟨j,Jj,Sj⟩:=mem_iUnion.mp no
    have same:j=i:=by
      by_contra neq
      exact Set.disjoint_left.mp (apart neq) Jj (eRead i z Z).2.1
    subst j
    rw [(eRead i z Z).2.2] at Sj
    exact (not_lt_of_ge ((P i).read _ ⟨abs_nonneg _,Z⟩).2.1.2) Sj
  have r(i:I)(z:ℝ×Y i)(Z:|z.1|<1):X.radius (q i z)=min 1 ((P i).factor*|z.1|):=by
    rw [X.exactClippedRadius i _ (eRead i z Z).2.1,(eRead i z Z).2.2]
    change min 1 (max 0 (φ i (zed i z)))=_
    rw [(P i).ratio,((P i).read _ ⟨abs_nonneg _,Z⟩).2.2.1,max_eq_right (mul_nonneg (P i).positiveFactor.le (abs_nonneg _))]
  let D(i:I)(z:ℝ×Y i):ActualFillingDouble d:=
    if Z:|z.1|<1 then actualFillingDoubleIncl d (if 0≤z.1 then true else false) ⟨q i z,hitK i z Z⟩
    else actualFillingDoubleIncl d true x₀
  have Dr(i:I)(z:ℝ×Y i)(Z:|z.1|<1):
      (D i z).val.2.val=q i z ∧ (D i z).val.1=(if 0≤z.1 then 1 else -1)*min 1 ((P i).factor*|z.1|):=by
    have raw:D i z=actualFillingDoubleIncl d (if 0≤z.1 then true else false) ⟨q i z,hitK i z Z⟩:=dif_pos Z
    rw [raw]
    refine ⟨rfl,?_⟩
    by_cases sign:0≤z.1
    · simp only [if_pos sign,actualFillingDoubleIncl,one_mul]
      exact r i z Z
    · simp only [if_neg sign,actualFillingDoubleIncl,neg_one_mul]
      exact congrArg Neg.neg (r i z Z)
  have S(i:I)(z:ℝ×Y i)(Z:|z.1|<1)(Kz:(P i).factor*|z.1|<1):
      D i z=short i ((P i).factor*z.1,z.2):=by
    have absK:|(P i).factor*z.1|=(P i).factor*|z.1|:=by rw [abs_mul,abs_of_pos (P i).positiveFactor]
    have prev:|((P i).factor*z.1,z.2).1|<1:=by rw [absK]; exact Kz
    obtain ⟨s₀,s₁⟩:=ShortRead i ((P i).factor*z.1,z.2) prev
    obtain ⟨_,_,E⟩:=(P i).sameShort _ ⟨abs_nonneg _,Z⟩ Kz
    obtain ⟨r₁,r₂⟩:=Dr i z Z
    apply Subtype.ext
    apply Prod.ext
    · rw [r₂,s₀,min_eq_right Kz.le]
      by_cases sign:0≤z.1
      · rw [if_pos sign,one_mul,abs_of_nonneg sign]
      · rw [if_neg sign,neg_one_mul,abs_of_neg (lt_of_not_ge sign),mul_neg,neg_neg]
    · apply Subtype.ext
      rw [r₁,s₁,absK,E]
  refine ⟨D,?_,Dr⟩
  intro i z Z
  let I₀:=RModel.prod 𝓘(ℝ,V i)
  have HZ:|z.1|<1:=Z
  let U₁:Set (ℝ×Y i):={w | |w.1|<1}
  have W₁:IsOpen U₁:=isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hz:z.1=0
  · let w:ℝ×Y i→ℝ×Y i:=fun a=>((P i).factor*a.1,a.2)
    have ws:ContMDiff I₀ I₀ ∞ w:=
      ((contMDiff_const.mul contMDiff_id : ContMDiff RModel RModel ∞ (fun x:ℝ=>(P i).factor*x)).comp
        contMDiff_fst).prodMk contMDiff_snd
    have m:w z∈U₁:=by change |(P i).factor*z.1|<1; rw [hz,mul_zero,abs_zero]; norm_num
    have g:ContMDiffAt I₀ CutModel ∞ (short i∘w) z:=
      ((SmoothShort i).contMDiffAt (W₁.mem_nhds m)).comp z ws.contMDiffAt
    refine g.congr_of_eventuallyEq ?_
    have one:IsOpen {w:ℝ×Y i|(P i).factor*|w.1|<1}:=
      isOpen_lt (continuous_const.mul (continuous_abs.comp continuous_fst)) continuous_const
    have zo:z∈{w:ℝ×Y i|(P i).factor*|w.1|<1}:=by
      change (P i).factor*|z.1|<1
      rw [hz,abs_zero,mul_zero]
      norm_num
    filter_upwards [W₁.eventually_mem HZ,one.eventually_mem zo] with v A B
    exact S i v A B
  · let β:Bool:=if 0≤z.1 then true else false
    have nn : 0 < |z.1| :=abs_pos.mpr hz
    have qU:q i z∈U:=by
      change 0<X.radius (q i z)
      rw [r i z HZ]
      exact lt_min zero_lt_one (mul_pos (P i).positiveFactor nn)
    let a':ℝ×Y i→ℝ:=fun u=> |u.1|
    have sign:∀ᶠ w in 𝓝 z,(if 0≤w.1 then true else false)=β:=by
      rcases lt_or_gt_of_ne hz with h|h
      · filter_upwards [(continuous_fst.tendsto z).eventually (Iio_mem_nhds h)] with w W
        rw [if_neg (not_le_of_gt W)]
        exact (if_neg (not_le_of_gt h)).symm
      · filter_upwards [(continuous_fst.tendsto z).eventually (Ioi_mem_nhds h)] with w W
        rw [if_pos W.le]
        exact (if_pos h.le).symm
    have sa:ContMDiffAt I₀ RModel ∞ a' z:=by
      rcases lt_or_gt_of_ne hz with h|h
      · refine (contMDiff_fst.contMDiffAt.neg : ContMDiffAt I₀ RModel ∞ (fun w:ℝ×Y i=> -w.1) z).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_fst.tendsto z).eventually (Iio_mem_nhds h)] with w W
        exact abs_of_neg W
      · refine (contMDiff_fst.contMDiffAt : ContMDiffAt I₀ RModel ∞ (fun w:ℝ×Y i=>w.1) z).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_fst.tendsto z).eventually (Ioi_mem_nhds h)] with w W
        exact abs_of_pos W
    have ea:a' z∈(P i).extended.target:=((P i).read _ ⟨abs_nonneg _,HZ⟩).1
    have ds:ContMDiffAt I₀ RModel ∞ (zed i) z:=
      ((contMDiffOn_iff_contDiffOn.mpr (P i).smoothInverse).contMDiffAt ((P i).extended.open_target.mem_nhds ea)).comp z sa
    have qs:ContMDiffAt I₀ CutModel ∞ (q i) z:=
      ((invSmooth i).contMDiffAt ((e i).open_target.mem_nhds (eRead i z HZ).1)).comp z
        (ds.prodMk contMDiff_snd.contMDiffAt)
    have m:q i z∈(page β).source:=(pgS β).symm ▸ qU
    have W:ContMDiffAt I₀ CutModel ∞ (page β∘q i) z:=
      ((pgSmooth β).1.contMDiffAt ((page β).open_source.mem_nhds m)).comp z qs
    refine W.congr_of_eventuallyEq ?_
    filter_upwards [W₁.eventually_mem HZ,sign,qs.continuousAt.tendsto.eventually (Uo.eventually_mem qU)] with w A S U'
    have eq:D i w=actualFillingDoubleIncl d (if 0≤w.1 then true else false) ⟨q i w,hitK i w A⟩:=dif_pos A
    change D i w=page β (q i w)
    rw [eq,S,pgRead β (q i w) U'] <;> rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_long_actual_band_from_any_fixed_rim_has_one_smooth_writer_in_the_original_filled_double
