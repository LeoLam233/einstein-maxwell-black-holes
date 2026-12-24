import C30RSeatSpin.OriginalPhysicalTheSameActualLogarithmicRosterProducesItsWholeMeasuredDiracExhaustionAndAllTheLabelledOriginalEndPricesR4
import C30RSeatSpin.OriginalPhysicalTheActualFiniteRosterHasOnePreAttachmentTableWithItsOwnAnglesAndSmallerRadii

/-! Cofinality survives the change from the original log description
to the compactified regular collar. We use only the actual original
compact cuts, the closed upper tail of the installed log product, and
connectedness of its true original angular label. The two radial
functions do not have to be identified. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology SpinEnd
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem c30rTod2_the_same_cofinal_topological_collar_covers_every_sufficiently_deep_original_logarithmic_mark
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    [CompactSpace Y][Nonempty Y][PreconnectedSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(T:ActualTopologicalProductCollar Q Y)
    (domain:∀q:Q,q∈T.U↔q∈e.source∧T.lower<(e q).1)
    (a:ℝ)(target:∀(d:ℝ)(y:Y),a<d→(d,y)∈e.target)
    (core:∀h:ℝ,∃K:Set Q,IsCompact K ∧ {q:Q|q∈e.source ∧ (e q).1≤h}⊆K)
    (s:ℝ)(hs:T.lower<s):
    ∃b:ℝ,∀q∈e.source,b<(e q).1→q∈(actualSpinTrueOpenTailAbovePhysicalHeight T s:Set Q):=by
  classical
  let v₀:=fun y:Y=>T.coordinates.symm (y,⟨s,hs⟩)
  let x₀:=fun y:Y=>(v₀ y).val
  let z₀:=fun y:Y=>(e (x₀ y)).1
  have vx:Continuous v₀:=T.coordinates.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have xx:Continuous x₀:=continuous_subtype_val.comp vx
  have zc₀:ContinuousOn (e∘x₀) univ:=
    e.continuousOn.comp xx.continuousOn (fun y _=>(domain _).mp (v₀ y).property |>.1)
  have zc:Continuous z₀:=continuous_fst.comp (continuousOn_univ.mp zc₀)
  obtain ⟨A,hA⟩:=(isCompact_range zc).bddAbove
  let b:=max A (max a T.lower)+1
  have ab:a<b:=by dsimp only [b]; linarith only [le_max_left a T.lower,le_max_right A (max a T.lower)]
  have lb:T.lower<b:=by dsimp only [b]; linarith only [le_max_right a T.lower,le_max_right A (max a T.lower)]
  have Ab:A<b:=by dsimp only [b]; linarith only [le_max_left A (max a T.lower)]
  let E:Set Q:={q|q∈e.source∧b<(e q).1}
  let F:Set Q:={q|∃h:q∈T.U,s≤(T.coordinates ⟨q,h⟩).2.val}
  let D:=actualSpinRawOriginalCollarClock T
  have inc(q:Q)(hq:q∈E):q∈T.U:=(domain q).mpr ⟨hq.1,lb.trans hq.2⟩
  have Deq(q:Q)(hq:q∈T.U):D q=(T.coordinates ⟨q,hq⟩).2.val:=
    actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate T q hq
  have sphere(q:Q)(hq:q∈E):D q≠s:=by
    intro eq
    let v:T.U:=⟨q,inc q hq⟩
    let y:=(T.coordinates v).1
    have read:(T.coordinates v).2.val=s:=(Deq q (inc q hq)).symm.trans eq
    have out:v₀ y=v:=by
      apply T.coordinates.injective
      rw [show T.coordinates (v₀ y)=(y,⟨s,hs⟩) from T.coordinates.apply_symm_apply _]
      exact Prod.ext rfl (Subtype.ext read.symm)
    have hit:z₀ y=(e q).1:=congrArg (fun p:T.U=>(e p.val).1) out
    have h: (e q).1≤A:=hit ▸ hA (mem_range_self y)
    exact (not_le_of_gt (Ab.trans hq.2)) h
  have cD:ContinuousOn D T.U:=by
    apply continuousOn_iff_continuous_restrict.mpr
    have eq:(T.U:Set Q).restrict D=(fun z:T.U=>(T.coordinates z).2.val):=
      funext (fun z=>Deq z.val z.property)
    change Continuous ((T.U:Set Q).restrict D)
    rw [eq]
    exact continuous_subtype_val.comp (continuous_snd.comp T.coordinates.continuous)
  have cofinal:∃q∈E,q∈F:=by
    by_contra! n
    obtain ⟨K,Kc,Ksub⟩:=core b
    have Fclosed:IsClosed F:=T.closedTail s hs
    have FK:F⊆K:=by
      intro q h
      have qin:=h.choose
      have qp: q∈e.source:=(domain q).mp qin |>.1
      exact Ksub ⟨qp,le_of_not_gt (fun hq=>n q ⟨qp,hq⟩ h)⟩
    have Fc:IsCompact F:=Kc.of_isClosed_subset Fclosed FK
    obtain ⟨R,Rmax⟩:=(Fc.image_of_continuousOn (cD.mono (fun q h=>h.choose))).bddAbove
    let m:=max s R+1
    have sm:s<m:=by dsimp only [m];linarith only [le_max_left s R]
    have Rm:R<m:=by dsimp only [m];linarith only [le_max_right s R]
    let y:Y:=Classical.ofNonempty
    let z:T.U:=T.coordinates.symm (y,⟨m,hs.trans sm⟩)
    have zr:(T.coordinates z).2.val=m:=
      congrArg (fun t:Y×Ioi T.lower=>t.2.val) (T.coordinates.apply_symm_apply (y,⟨m,hs.trans sm⟩))
    have zF:z.val∈F:=⟨z.property,zr.symm ▸ sm.le⟩
    have sub:D z.val≤R:=Rmax (mem_image_of_mem D zF)
    rw [Deq z.val z.property,zr] at sub
    exact (not_le_of_gt Rm) sub
  let V:=Ioi b×ˢ(univ:Set Y)
  have tar:V⊆e.target:=fun z hz=>target z.1 z.2 (ab.trans hz.1)
  have Vp:IsPreconnected V:=isPreconnected_Ioi.prod isPreconnected_univ
  have image:e.symm '' V=E:=by
    ext q
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨e.map_target (tar hu),by rw [e.right_inv (tar hu)];exact hu.1⟩
    · intro hq
      exact ⟨e q,⟨hq.2,mem_univ _⟩,e.left_inv hq.1⟩
  have Ep:IsPreconnected E:=image ▸ Vp.image e.symm (e.continuousOn_symm.mono tar)
  have ord:(D '' E).OrdConnected:=(Ep.image D (cD.mono inc)).ordConnected
  obtain ⟨qPlus,qE,hq⟩:=cofinal
  obtain ⟨pT,ps⟩:=hq
  have pS:s≤D qPlus:=by rw [Deq qPlus pT];exact ps
  refine ⟨b,?_⟩
  intro p pe sp
  have pE:p∈E:=⟨pe,sp⟩
  have high:s<D p:=by
    by_contra! le
    have sI:s∈D '' E:=ord.out (mem_image_of_mem D pE) (mem_image_of_mem D qE) ⟨le,pS⟩
    obtain ⟨q,qE,sq⟩:=sI
    exact sphere q qE sq
  exact (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate T s p).mpr
    ⟨inc p pE,(Deq p (inc p pE)) ▸ high⟩

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_same_cofinal_topological_collar_covers_every_sufficiently_deep_original_logarithmic_mark

