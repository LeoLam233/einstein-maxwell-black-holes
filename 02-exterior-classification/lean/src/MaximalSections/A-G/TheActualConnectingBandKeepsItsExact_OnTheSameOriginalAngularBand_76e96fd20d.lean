import C30RTod5TheWholeActualPhysicalFillingBandReachesBackToEachFixedOriginalCausalRimAndKeepsItsSmoothTrueJoinR5
import C30RTod5TheOriginalLogCutDepthsGiveTheExactThreePhysicalRatioBandsAndOneFixedRetainedCausalCoreR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

/-- The two endpoints of each long band lie on the two literal copies
of an earlier fixed original rim, even when the filling seam and the
support of the terminal weight recede. In particular the outer line
may cross through the same cut point which was fixed before selecting
any cofinal filling. The unaltered compact core is the original one. -/
theorem c30rTod5_the_two_ended_actual_long_band_cover_keeps_its_exact_signed_physical_coordinate_and_each_literal_angular_label
    {Q I E:Type*}[TopologicalSpace Q][Fintype I][NormedAddCommGroup E][NormedSpace ℝ E]
    {Y V:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,NormedAddCommGroup (V i)][∀i,NormedSpace ℝ (V i)]
    [∀i,ChartedSpace (V i) (Y i)]{J:I→Type*}
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a b₀ h b c:I→ℝ)
    (early:∀i,a i<b₀ i)(rim:∀i,b₀ i<h i)(inOld:∀i,h i≤b i)(late:∀i,b i<c i)
    (target:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
    (apart:Pairwise (Disjoint on (fun i=>(e i).source)))
    (φ:I→ℝ→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
    (price:∀i,StrictAnti (φ i) ∧ φ i (b i)=1)
    (P:∀i,C30RTod5PhysicalLongRadialBand (φ i) (p i) (b₀ i) (b i) (c i))
    (X:C30RTod5SamePhysicalCutRadius e c φ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σi,J i) E)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)
    (R:C30RTod5ActualSameTruncationShellRoster A L I)
    (side:∀i,R.side i=Subtype.val ⁻¹' (e i).source) (hiOne:∀i,R.hi i<1) :
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:ChartedSpace SpaceModel (ActualFillingDouble d):=C.sameChartedSpace d
    ∀ D:(∀i,ℝ×Y i→ActualFillingDouble d),
      (∀i,ContMDiffOn (RModel.prod 𝓘(ℝ,V i)) CutModel ∞ (D i) {z | |z.1|<1})→
      (∀i z,|z.1|<1→ (D i z).val.2.val=(e i).symm ((P i).extended.symm |z.1|,z.2) ∧
        (D i z).val.1=(if 0≤z.1 then 1 else -1)*min 1 ((P i).factor*|z.1|))→
      ∃ (U:Set K) (G:∀i,ℝ×Y i→ActualFillingDouble d) (O:∀i,Opens (ℝ×Y i)),
        IsCompact U ∧ U⊆R.baseClosedᶜ ∧
        (Subtype.val : K→Q) '' U=c30rTod5SameOriginalCut e h ∧
        (∀i,Icc (0:ℝ) 1×ˢ(univ:Set (Y i))⊆O i ∧ ContMDiffOn (RModel.prod 𝓘(ℝ,V i)) CutModel ∞ (G i) (O i)) ∧
        (∀i y,(G i (0,y)).val.2∈U ∧ (G i (1,y)).val.2=(G i (0,y)).val.2) ∧
        (∀i (q:K),q.val∈(e i).source→(e i q.val).1=h i→
          let y:=(e i q.val).2
          G i (0,y)=actualFillingDoubleIncl d true q ∧ G i (1,y)=actualFillingDoubleIncl d false q) ∧
        (∀ x:ActualFillingDouble d,x.val.2∈U ∨ ∃ (i:I) (z:ℝ×Y i),z.1∈Icc (0:ℝ) 1 ∧ G i z=x) ∧
        (∀i z,z∈O i→
          let a:=(P i).ψ (h i)*(1-2*z.1)
          |a|<1 ∧ (G i z).val.2.val=(e i).symm ((P i).extended.symm |a|,z.2) ∧
          (G i z).val.1=(if 0≤a then 1 else -1)*min 1 ((P i).factor*|a|) ∧ G i z=D i (a,z.2)) :=by
  classical
  intro K d C
  letI:ChartedSpace SpaceModel (ActualFillingDouble d):=C.sameChartedSpace d
  intro D DS DR
  let U:Set K:=Subtype.val ⁻¹' c30rTod5SameOriginalCut e h
  have hh(i:I):h i<c i:=(inOld i).trans_lt (late i)
  have Uin(q:Q)(Q:q∈c30rTod5SameOriginalCut e h):q∈K:=by
    intro bad
    obtain ⟨i,T,hz⟩:=mem_iUnion.mp bad
    exact Q (mem_iUnion.mpr ⟨i,T,(hh i).trans hz⟩)
  have image:(Subtype.val : K→Q) '' U=c30rTod5SameOriginalCut e h:=by
    ext q
    exact ⟨fun ⟨p,P,E⟩=>E ▸ P,fun R=>⟨⟨q,Uin q R⟩,R,rfl⟩⟩
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp X.compactCut
  have op(i:I):IsOpen {q:Q|q∈(e i).source ∧ h i<(e i q).1}:=
    (e i).continuousOn.fst.isOpen_inter_preimage (e i).open_source isOpen_Ioi
  have uc:IsCompact U:=((isOpen_iUnion op).isClosed_compl.preimage continuous_subtype_val).isCompact
  have keep:U⊆R.baseClosedᶜ:=by
    intro q Q bad
    obtain ⟨i,T,r⟩:=mem_iUnion.mp bad
    have TT:=T
    rw [side i] at TT
    have E:q.val∈(e i).source:=TT
    have hz:(e i q.val).1≤h i:=le_of_not_gt (fun v=>Q (mem_iUnion.mpr ⟨i,E,v⟩))
    have qphi:1≤φ i ((e i q.val).1):=(price i).2.ge.trans ((price i).1.antitone (hz.trans (inOld i)))
    have qone:X.radius q.val=1:=by rw [X.exactClippedRadius i q.val E,min_eq_left (qphi.trans (le_max_right _ _))]
    change X.radius q.val≤R.hi i at r
    rw [qone] at r
    exact (not_le_of_gt (hiOne i)) r
  let α(i:I):ℝ:=(P i).ψ (h i)
  have ap(i:I):0<α i:=by simpa only [α,(P i).right] using (P i).antitone (hh i)
  have a1(i:I):α i<1:=by simpa only [α,(P i).left] using (P i).antitone (rim i)
  have ah(i:I):(P i).extended.symm (α i)=h i:=by
    have S:h i∈(P i).extended.source:=(P i).source.symm ▸ rim i
    rw [show α i=(P i).extended (h i) from ((P i).exact _).symm,(P i).extended.left_inv S]
  let w(i:I)(z:ℝ×Y i):ℝ×Y i:=(α i*(1-2*z.1),z.2)
  let G(i:I):ℝ×Y i→ActualFillingDouble d:=D i∘w i
  let O(i:I):Opens (ℝ×Y i):=⟨{z| |(w i z).1|<1},
    isOpen_lt (continuous_abs.comp ((continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_fst))) : Continuous (fun z:ℝ×Y i=>(w i z).1))) continuous_const⟩
  have acc(i:I)(z:ℝ×Y i)(Z:z.1∈Icc (0:ℝ) 1):z∈O i:=by
    change |α i*(1-2*z.1)|<1
    have q:|1-2*z.1|≤1:=abs_le.mpr ⟨by linarith only [Z.2],by linarith only [Z.1]⟩
    rw [abs_mul,abs_of_pos (ap i)]
    exact ((mul_le_mul_of_nonneg_left q (ap i).le).trans_eq (mul_one _)).trans_lt (a1 i)
  have ww(i:I):ContMDiff (RModel.prod 𝓘(ℝ,V i)) (RModel.prod 𝓘(ℝ,V i)) ∞ (w i):=by
    have s:ContMDiff RModel RModel ∞ (fun z:ℝ=>α i*(1-2*z)):=contMDiff_iff_contDiff.mpr (by fun_prop)
    exact (s.comp contMDiff_fst).prodMk contMDiff_snd
  have w₀(i:I)(y:Y i):w i (0,y)=(α i,y):=by simp [w]
  have w₁(i:I)(y:Y i):w i (1,y)=(-α i,y):=by
    change (α i*(1-2*(1:ℝ)),y)=(-α i,y)
    congr 1
    ring
  have foot(i:I)(y:Y i):
      (G i (0,y)).val.2.val=(e i).symm (h i,y) ∧
      (G i (1,y)).val.2.val=(e i).symm (h i,y):=by
    constructor
    · change (D i (w i (0,y))).val.2.val=_
      rw [w₀,(DR i (α i,y) (by simpa only [abs_of_pos (ap i)] using a1 i)).1,abs_of_pos (ap i),ah]
    · change (D i (w i (1,y))).val.2.val=_
      rw [w₁,(DR i (-α i,y) (by simpa only [abs_neg,abs_of_pos (ap i)] using a1 i)).1,abs_neg,abs_of_pos (ap i),ah]
  have tile(i:I)(y:Y i):(h i,y)∈(e i).target:=by
    rw [target i]
    exact ⟨(early i).trans (rim i),mem_univ _⟩
  have rimOne(i:I)(y:Y i):(e i).symm (h i,y)∈c30rTod5SameOriginalCut e h:=by
    intro bad
    obtain ⟨j,H,v⟩:=mem_iUnion.mp bad
    have ji:j=i:=by
      by_contra N
      exact Set.disjoint_left.mp (apart N) H ((e i).map_target (tile i y))
    subst j
    rw [(e i).right_inv (tile i y)] at v
    exact (lt_irrefl _) v
  refine ⟨U,G,O,uc,keep,image,(fun i=>⟨fun z Z=>acc i z Z.1,(DS i).comp (ww i).contMDiffOn (fun _ Z=>Z)⟩),?_,?_,?_,?_⟩
  · intro i y
    refine ⟨?_,Subtype.ext ((foot i y).2.trans (foot i y).1.symm)⟩
    change (G i (0,y)).val.2.val∈c30rTod5SameOriginalCut e h
    rw [(foot i y).1]
    exact rimOne i y
  · intro i q Q E y
    have same:(e i).symm (h i,y)=q.val:=by
      rw [←E]
      exact (e i).left_inv Q
    have fq:X.radius q.val=min 1 ((P i).factor*α i):=by
      rw [X.exactClippedRadius i q.val Q,E,(P i).ratio,max_eq_right (mul_nonneg (P i).positiveFactor.le (ap i).le)]
    have fw₀:(G i (0,y)).val.1=X.radius q.val:=by
      change (D i (w i (0,y))).val.1=_
      rw [w₀,(DR i (α i,y) (by simpa only [abs_of_pos (ap i)] using a1 i)).2]
      simpa only [abs_of_pos (ap i),if_pos (ap i).le,one_mul] using fq.symm
    have fw₁:(G i (1,y)).val.1= -(X.radius q.val):=by
      change (D i (w i (1,y))).val.1=_
      rw [w₁,(DR i (-α i,y) (by simpa only [abs_neg,abs_of_pos (ap i)] using a1 i)).2]
      simpa only [abs_neg,abs_of_pos (ap i),if_neg (not_le_of_gt (neg_neg_of_pos (ap i))),neg_one_mul] using congrArg Neg.neg fq.symm
    exact ⟨Subtype.ext (Prod.ext fw₀ (Subtype.ext ((foot i y).1.trans same))),
      Subtype.ext (Prod.ext fw₁ (Subtype.ext ((foot i y).2.trans same)))⟩
  · intro x
    by_cases T:x.val.2∈U
    · exact Or.inl T
    right
    have t₀:x.val.2.val∈⋃i,{q:Q|q∈(e i).source ∧ h i<(e i q).1}:=by
      by_contra mis
      exact T mis
    obtain ⟨i,rx,deep⟩:=mem_iUnion.mp t₀
    let l:ℝ:=(e i x.val.2.val).1
    let z:Y i:=(e i x.val.2.val).2
    have cut:l≤c i:=le_of_not_gt (fun N=>x.val.2.property (mem_iUnion.mpr ⟨i,rx,N⟩))
    let s:ℝ:=(P i).ψ l
    have s0:0≤s:=by
      have a: (P i).ψ (c i)≤(P i).ψ l:=(P i).antitone.antitone cut
      simpa only [s,(P i).right] using a
    have sa:s<α i:=(P i).antitone deep
    have pa:l∈(P i).extended.source:=(P i).source.symm ▸ ((rim i).trans deep)
    have inv:(P i).extended.symm s=l:=by rw [show s=(P i).extended l from ((P i).exact _).symm,(P i).extended.left_inv pa]
    have dRead:d x.val.2=min 1 ((P i).factor*s):=by
      change X.radius x.val.2.val=_
      rw [X.exactClippedRadius i _ rx,(P i).ratio]
      exact congrArg (min 1) (max_eq_right (mul_nonneg (P i).positiveFactor.le s0))
    let ξ:ℝ:=if 0≤x.val.1 then s else -s
    have hξ:|ξ|=s:=by by_cases Z:0≤x.val.1 <;> simp [ξ,Z,s0]
    let v:ℝ:=(α i-ξ)/(2*α i)
    have den:0<2*α i:=mul_pos (by norm_num) (ap i)
    have av:v∈Icc (0:ℝ) 1:=by
      have H:=abs_le.mp (show |ξ|≤α i by rw [hξ];exact sa.le)
      exact ⟨div_nonneg (sub_nonneg.mpr H.2) den.le, (div_le_iff₀ den).mpr (by linarith only [H.1])⟩
    have vw:w i (v,z)=(ξ,z):=by
      change (α i*(1-2*((α i-ξ)/(2*α i))),z)=(ξ,z)
      congr 1
      field_simp [(ap i).ne']
      <;> ring
    have pz : |ξ| < 1 := hξ ▸ (sa.trans (a1 i))
    obtain ⟨x₁,x₂⟩:=DR i (ξ,z) pz
    refine ⟨i,(v,z),av,?_⟩
    change D i (w i (v,z))=x
    rw [vw]
    apply Subtype.ext
    apply Prod.ext
    · rw [x₂,hξ,←dRead,←actualFillingDouble_abs_coordinate d A.dnonneg x]
      by_cases H:0≤x.val.1
      · rw [abs_of_nonneg H,show ξ=s from if_pos H,if_pos s0,one_mul]
      · have sx:s≠0:=by
          intro hh
          have hx:d x.val.2=0:=by simp [dRead,hh]
          have J:=actualFillingDouble_abs_coordinate d A.dnonneg x
          exact H (by rw [←abs_eq_zero.mp (J.trans hx)])
        rw [abs_of_neg (lt_of_not_ge H),show ξ= -s from if_neg H,
          if_neg (not_le_of_gt (neg_neg_of_pos (lt_of_le_of_ne s0 sx.symm))),neg_one_mul,neg_neg]
    · apply Subtype.ext
      rw [x₁,hξ,inv]
      exact (e i).left_inv rx

  · intro i z Z a
    have zr:|(w i z).1|<1:=Z
    have eq:w i z=(a,z.2):=rfl
    obtain ⟨E₁,E₂⟩:=DR i (w i z) zr
    rw [eq] at E₁ E₂
    exact ⟨zr,E₁,E₂,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_ended_actual_long_band_cover_keeps_its_exact_signed_physical_coordinate_and_each_literal_angular_label

