import C30RTod5TheCofinalPhysicalEndReplacementKeepsTheSameOriginalOrbitCoreAndNativeClockWindows
import C30RTod5TheActualHeterogeneousPhysicalLogAtlasBuildsTheWholeSmoothCompactCutAndItsLiteralSignedTerminalShellsR2
import C30RTod5TheSameNativeRadialTruncationsLeaveEveryFixedOriginalCompactInsideTheTrueZeroCutoffRoom
import C30RTod5TheOriginalLogCutDepthsGiveTheExactThreePhysicalRatioBandsAndOneFixedRetainedCausalCoreR2

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Q I:Type*}[TopologicalSpace Q][Finite I]
  {Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]

/-- Changes only the numerical depth of the head of the cut. The
original end room and its log variable are literally unchanged. -/
def c30rTod5TheVerySamePhysicalClockBookAtHigherCutHeads
    (C:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (a: I→ℝ)(target:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
    (room:∀i,(C.room i:Set Q)=(e i).source)(depth:∀i,C.depth i=fun q=>(e i q).1)
    (b:I→ℝ)(ab:∀i,a i<b i)(wide:∀i,C.start i≤b i):
    ActualGraphNativeLogClockCollars Q I where
  room:=C.room
  depth:=C.depth
  start:=b
  continuousDepth:=C.continuousDepth
  separate:=C.separate
  closedHigh:=fun i s z=>C.closedHigh i s ((wide i).trans z)
  compactSlab:=by
    intro i d _
    rw [room i,depth i]
    have sub:Icc (b i) d×ˢ(univ:Set (Y i))⊆(e i).target:=by
      rw [target i]
      exact fun _ q=>⟨(ab i).trans_le q.1.1,q.2⟩
    rw [c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse (e i) _ sub]
    exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn ((e i).symm.continuousOn.mono sub)
  initialComplement:=c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C b wide

/-- One concrete cofinal sequence uses the same disjoint actual log
products for every smooth compact cut and its terminal half atlas.
The late threshold for the *same* matched function may already have
been prescribed; the moving head is taken strictly deeper. The two
spatial directions of the actual inner and AF charts can retain their
original, heterogeneous angle models. -/
theorem c30rTod5_one_genuine_cofinal_sequence_of_the_same_clock_cuts_has_its_actual_original_core_and_every_physical_signed_terminal_atlas
    [T2Space Q][SecondCountableTopology Q][PreconnectedSpace Q]
    [ChartedSpace SpaceModel Q][IsManifold CutModel ∞ Q][Fintype I]
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {F:I→Type*}[∀i,NormedAddCommGroup (F i)][∀i,NormedSpace ℝ (F i)]
    [∀i,ChartedSpace (F i) (Y i)]{J:I→Type*}
    (C:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (a m:I→ℝ)(target:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
    (room:∀i,(C.room i:Set Q)=(e i).source)(depth:∀i,C.depth i=fun q=>(e i q).1)
    (outer:I→Bool)(θ:∀i,J i→OpenPartialHomeomorph (Y i) E)
    (θcov:∀i y,∃j,y∈(θ i j).source)
    (eS:∀i,ContMDiffOn CutModel (RModel.prod 𝓘(ℝ,F i)) ∞ (e i) (e i).source)
    (eI:∀i,ContMDiffOn (RModel.prod 𝓘(ℝ,F i)) CutModel ∞ (e i).symm (e i).target)
    (θS:∀i j,ContMDiffOn 𝓘(ℝ,F i) 𝓘(ℝ,E) ∞ (θ i j) (θ i j).source)
    (θI:∀i j,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F i) ∞ (θ i j).symm (θ i j).target)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)(i₀:I)(y₀:Y i₀) :
    let b (n:ℕ)(i:I):ℝ:=max (C.start i) (max (a i) (m i))+(n:ℝ)+1
    let h(n:ℕ)(i:I):ℝ:=b n i+1
    let c(n:ℕ)(i:I):ℝ:=h n i+Real.log 8+1
    let K(n:ℕ):Set Q:=c30rTod5SameOriginalCut e (c n)
    (∀n,∃ (φ:I→ℝ→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)(v:I→ℝ)
      (X:C30RTod5SamePhysicalCutRadius e (c n) φ)
      (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:K n→Q)) Q (Σ i,J i) E)
      (R:C30RTod5ActualSameTruncationShellRoster A L I),
      (∀i,C.start i≤b n i ∧ m i<b n i ∧ a i<b n i) ∧
      (∀i,v i≠0 ∧ (p i).source=Ioi (b n i) ∧
        ∀x,let σ:ℝ:=if outer i then 1 else -1
          p i x=v i*(Real.exp (σ*x)-Real.exp (σ*c n i))) ∧
      R.label=Sigma.fst ∧ (∀i,R.side i=Subtype.val ⁻¹' (e i).source) ∧
      (∀i q,q∈R.side i→X.radius q.val<R.hiOpen i→b n i<(e i q.val).1) ∧
      (∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧
        L (A.core p q)=(extChartAt CutModel p) q.val) ∧
      (∀p (q:K n),0<X.radius q.val→q.val∈(extChartAt CutModel p).source→q∈(A.core p).source) ∧
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source) ∧
      (∀j,(A.terminal j).target=(fun z:Ici (0:ℝ)×E=>(z.1.val,z.2)) ⁻¹' (c30rTod5PhysicalRimChart e p θ j).target) ∧
      ∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val) ∧
    ∀ S:Set Q,IsCompact S→∀ᶠ n in atTop,
      ∃ V:Set Q,IsOpen V ∧ S⊆V ∧
        V⊆K n ∧ ∀q∈V,∀i,q∈(e i).source→(e i q).1<b n i:=by
  classical
  intro b h c K
  have wide(n:ℕ)(i:I):C.start i≤b n i:=by
    have nn : (0:ℝ)≤n:=Nat.cast_nonneg n
    dsimp only [b]
    linarith only [le_max_left (C.start i) (max (a i) (m i)),nn]
  have ab(n:ℕ)(i:I):a i<b n i:=by
    have u: a i≤max (C.start i) (max (a i) (m i)):=(le_max_left _ _).trans (le_max_right _ _)
    have nn : (0:ℝ)≤n:=Nat.cast_nonneg n
    dsimp only [b]
    linarith only [u,nn]
  have mb(n:ℕ)(i:I):m i<b n i:=by
    have u:m i≤max (C.start i) (max (a i) (m i)):=(le_max_right _ _).trans (le_max_right _ _)
    have nn : (0:ℝ)≤n:=Nat.cast_nonneg n
    dsimp only [b]
    linarith only [u,nn]
  have bh(n:ℕ)(i:I):b n i<h n i:=lt_add_one _
  have hc(n:ℕ)(i:I):h n i+Real.log 8<c n i:=lt_add_one _
  have bc(n:ℕ)(i:I):b n i<c n i:=by
    have l:0<Real.log (8:ℝ):=Real.log_pos (by norm_num)
    linarith only [bh n i,hc n i,l]
  constructor
  · intro n
    let N:=c30rTod5TheVerySamePhysicalClockBookAtHigherCutHeads C e a target room depth (b n) (ab n) (wide n)
    let g(i:I):ℝ:=(c30rTod5PhysicalDepthGap (outer i) (c n i) (b n i))⁻¹
    let eps(i:I):ℝ:=c30rTod5OriginalRatioScale (outer i) (c n i)
    let lo(i:I):ℝ:=g i*(if outer i then eps i else eps i/4)
    let hi(i:I):ℝ:=g i*(if outer i then 2*eps i else 3*eps i/4)
    let top(i:I):ℝ:=g i*(if outer i then 5*eps i/2 else eps i)
    have inequalities(i:I):0<lo i∧lo i<hi i∧hi i<top i∧top i<1:=by
      obtain ⟨sp,gp,z,anti,one,lp,lh,ht,mid,lt1,_⟩:=
        c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
          (outer i) (b n i) (h n i) (c n i) (bh n i) (hc n i)
      exact ⟨lp,lh,ht,mid.trans lt1⟩
    obtain ⟨φ,p,v,X,v0,props,exactRadius,A,R,label,side,deep,native,enter,dom,cod,rd⟩:=
      c30rTod5_the_same_actual_clock_book_in_its_own_heterogeneous_angular_models_builds_every_native_signed_cut_and_terminal_room
        N e a (c n) room depth (ab n) (bc n) target outer θ θcov eS eI θS θI L lo hi top
        (fun i=>(inequalities i).1) (fun i=>(inequalities i).2.1) (fun i=>(inequalities i).2.2.1)
        (fun i=>(inequalities i).2.2.2) i₀ y₀
    refine ⟨φ,p,v,X,A,R,(fun i=>⟨wide n i,mb n i,ab n i⟩),?_,label,side,deep,native,enter,dom,cod,rd⟩
    intro i
    exact ⟨v0 i,(props i).2.2.2.2.1,exactRadius i⟩
  · intro S SC
    have close(i:I):IsClosed {q:Q|q∈(e i).source∧C.start i≤(e i q).1}:=by
      change IsClosed ((e i).source∩(fun q=>(e i q).1) ⁻¹' Ici (C.start i))
      rw [←room i,←depth i]
      exact C.closedHigh i (C.start i) le_rfl
    have fa(i:I):Tendsto (fun n:ℕ=>b n i) atTop atTop:=by
      have nat_real:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
      have h:=tendsto_atTop_add_const_left atTop (max (C.start i) (max (a i) (m i))+1) nat_real
      convert h using 1
      funext n
      dsimp only [b]
      ring
    have old:=c30rTod5_true_individual_radial_thresholds_exhaust_all_original_compacts_in_open_rooms
      e C.start close b wide fa
    filter_upwards [old.2 S SC] with n hn
    let V:=(⋃ i,{q:Q|q∈(e i).source∧b n i≤(e i q).1})ᶜ
    have rank(q:Q)(hq:q∈V)(i:I)(hi:q∈(e i).source):(e i q).1<b n i:=
      lt_of_not_ge (fun v=>hq (mem_iUnion.mpr ⟨i,hi,v⟩))
    refine ⟨V,(old.1 n).1,hn,?_,rank⟩
    intro q hq bad
    obtain ⟨i,hi,v⟩:=mem_iUnion.mp bad
    exact (not_lt_of_ge ((rank q hq i hi).le.trans (bc n i).le)) v

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5TheVerySamePhysicalClockBookAtHigherCutHeads
#print axioms EMClassification.Tod4.c30rTod5_one_genuine_cofinal_sequence_of_the_same_clock_cuts_has_its_actual_original_core_and_every_physical_signed_terminal_atlas
