import C30RSeatSpin.OriginalPhysicalTheSameLocallyUniqueMaterialRoofsPatchAndReadEveryOriginalStationaryAngleR2
import C30RSeatSpin.OriginalPhysicalTheSameWholeFiniteMaterialRoofPaysItsActualJointHyperbolicRadiusInverseR4
import C30RSeatSpin.OriginalPhysicalTheSameActualFiniteMeridianGivesARegularLogCollarCofinalWithItsOriginalNormalizedEnd

/-! The new normal radius is the exact positive Lorentzian meridian's
r*cosh clock. Its true angular labels are the co-rotated original ones,
and its attachment has small closed cuts on the same original end. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology TopologicalSpace SpinEnd
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem c30rTod2_the_same_bounded_uncut_material_roof_gives_the_actual_cofinal_reflecting_collar_with_its_genuine_original_radial_and_angular_reader
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (T:ActualTopologicalProductCollar Q Y)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(a b B d κ:ℝ)(ab:a<b)(dp:0<d)
    (small:Real.exp (-b)≤d)
    (et:∀s>a,∀y:Y,(s,y)∈e.target)
    (oldRoom:∀q:Q,q∈T.U↔q∈e.source∧T.lower<(e q).1)
    (oldRead:∀q:T.U,(T.coordinates q).2.val=(e q.val).1)
    (P:ℝ→Y→Y)(Pc:Continuous (fun z:ℝ×Y=>P z.1 z.2))
    (zero:∀y,P 0 y=y)(add:∀s t y,P (s+t) y=P s (P t y))
    (u:Q→ℝ)(uc:Continuous u)(height:∀q∈e.source,b<(e q).1→u q∈Icc (-B) B)
    (h:ℝ×Y→ℝ):
    let A:=Ioo (0:ℝ) d×ˢ(univ:Set Y)
    let x:=fun p:ℝ×Y=>p.1*Real.cosh (κ*h p)
    ContinuousOn h A →
    (∀p∈A,h p∈Icc (-B) B ∧
      (∀t∈Icc (-B) B,t=u (e.symm (-Real.log p.1,P (-t) p.2))↔t=h p) ∧
      (∃D>0,HasDerivAt (fun r:ℝ=>x (r,p.2)) D p.1)) →
    ∃c>0,∃(k:OpenPartialHomeomorph Q (ℝ×Y))(v:ℝ×Y→ℝ),
      let Tpos:=Ioo (0:ℝ) c×ˢ(univ:Set Y)
      let X:=fun q:Q=>Real.exp (-(e q).1)*Real.cosh (κ*u q)
      k.target=Tpos ∧
      (∀q,q∈k.source↔q∈e.source∧b<(e q).1∧0<X q∧X q<c) ∧
      (∀q∈k.source,k q=(X q,P (u q) (e q).2)) ∧
      (∀p∈Tpos,(v p,p.2)∈A ∧ x (v p,p.2)=p.1 ∧
        k.symm p=e.symm (-Real.log (v p),P (-h (v p,p.2)) p.2)) ∧
      ∃ W:ActualTopologicalProductCollar Q Y,
        ((W.U:Set Q)⊆k.source) ∧ ((W.U:Set Q)⊆T.U) ∧
        (∀q:W.U,(W.coordinates q).1=(k q.val).2 ∧ Real.exp (-(W.coordinates q).2.val)=(k q.val).1) ∧
        ∀t:ℝ,W.lower<t→∃s:ℝ,T.lower<s∧
          (actualSpinTrueOpenTailAbovePhysicalHeight T s:Set Q)⊆actualSpinTrueOpenTailAbovePhysicalHeight W t:=by
  intro A x hc actual
  let V:=Ioi b×ˢ(univ:Set Y)
  let f:=u∘e.symm
  let vh:=fun z:ℝ×Y=>h (Real.exp (-z.1),z.2)
  have etV:V⊆e.target:=fun z hz=>et z.1 (ab.trans hz.1) z.2
  have fc:ContinuousOn f V:=uc.comp_continuousOn (e.continuousOn_symm.mono etV)
  have fB(z:ℝ×Y)(hz:z∈V):f z∈Icc (-B) B:=by
    have zz:=etV hz
    apply height (e.symm z) (e.map_target zz)
    rw [e.right_inv zz]
    exact hz.1
  have clocks:=c30rTod2_the_same_actual_whole_corotating_root_reads_every_stationary_label_and_its_own_material_inverse
    P zero add f h B b d small hc fB (fun p hp=>⟨(actual p hp).1,(actual p hp).2.1⟩)
  obtain ⟨xc,lo,v,vc,inv⟩:=
    c30rTod2_the_same_whole_bounded_finite_roof_supplies_one_continuous_inverse_of_its_actual_hyperbolic_radial_coordinate
      h κ B d dp hc (fun p hp=>⟨(actual p hp).1,(actual p hp).2.2⟩)
  let c:=Real.exp (-b)/2
  have cp:0<c:=half_pos (Real.exp_pos _)
  have cb:c≤Real.exp (-b):=(half_lt_self (Real.exp_pos _)).le
  have cd:c≤d:=cb.trans small
  let O:=Ioi a×ˢ(univ:Set Y)
  have Oo:IsOpen O:=isOpen_Ioi.prod isOpen_univ
  let e₀:OpenPartialHomeomorph Q (ℝ×Y):=(e.symm.restrOpen O Oo).symm
  have eqTar:e₀.target=O:=by
    change e.target∩O=O
    exact inter_eq_right.mpr (fun z hz=>et z.1 hz.1 z.2)
  have src₀:e₀.source=e.source∩e ⁻¹' O:=rfl
  let W:=Ioo (0:ℝ) c×ˢ(univ:Set Y)
  have AW:W⊆A:=fun p hp=>⟨⟨hp.1.1,hp.1.2.trans_le cd⟩,mem_univ _⟩
  have UA:Ioo (0:ℝ) (Real.exp (-b))×ˢ(univ:Set Y)⊆A:=fun p hp=>
    ⟨⟨hp.1.1,hp.1.2.trans_le small⟩,mem_univ _⟩
  let F:=fun z:ℝ×Y=>(x (Real.exp (-z.1),P (f z) z.2),P (f z) z.2)
  obtain ⟨k,src,tar,kf,kb⟩:=
    the_same_finite_corotating_meridian_and_regular_radius_give_one_actual_open_product_chart_on_the_original_orbit
      e₀ a b c d ab cp cd cb eqTar P Pc zero add f vh x v fc clocks.1 clocks.2.1 clocks.2.2
      (xc.mono UA) (fun z hz=>lo z (UA hz)) (vc.mono AW) (fun z hz=>inv z (AW hz))
  let X:=fun q:Q=>Real.exp (-(e q).1)*Real.cosh (κ*u q)
  have main(q:Q)(he:q∈e.source)(deep:b<(e q).1):F (e q)=(X q,P (u q) (e q).2):=by
    have Wq:e q∈V:=⟨deep,mem_univ _⟩
    have orig:f (e q)=u q:=congrArg u (e.left_inv he)
    have hr:h (Real.exp (-(e q).1),P (f (e q)) (e q).2)=f (e q):=clocks.2.1 Wq
    change (Real.exp (-(e q).1)*Real.cosh (κ*h (Real.exp (-(e q).1),P (f (e q)) (e q).2)),P (f (e q)) (e q).2)=_
    rw [hr,orig]
  have closedSrc(q:Q):q∈k.source↔q∈e.source∧b<(e q).1∧0<X q∧X q<c:=by
    rw [src,src₀]
    change (q∈e.source ∧ e q∈O) ∧ e q∈V ∧ F (e q)∈W ↔ _
    constructor
    · rintro ⟨⟨he,_⟩,deep,p⟩
      rw [main q he deep.1] at p
      exact ⟨he,deep.1,p.1.1,p.1.2⟩
    · rintro ⟨he,deep,pos,rc⟩
      refine ⟨⟨he,⟨ab.trans deep,mem_univ _⟩⟩,⟨deep,mem_univ _⟩,
        ?_⟩
      rw [main q he deep]
      exact ⟨⟨pos,rc⟩,mem_univ _⟩
  have reads(q:Q)(kq:q∈k.source):k q=(X q,P (u q) (e q).2):=by
    have hq:=(closedSrc q).mp kq
    exact (kf q).trans (main q hq.1 hq.2.1)
  have readBack(p:ℝ×Y)(hp:p∈W):k.symm p=e.symm (-Real.log (v p),P (-h (v p,p.2)) p.2):=by
    have pv:0<v p:=(inv p (AW hp)).1.1
    calc k.symm p=e.symm (-Real.log (v p),P (-h (Real.exp (-(-Real.log (v p))),p.2)) p.2):=kb p
         _=_:=by rw [neg_neg,Real.exp_log pv]
  have bnd(q:Q)(qe:q∈e.source)(dq:b<(e q).1):|κ*u q|≤|κ| * B:=by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (height q qe dq)) (abs_nonneg _)
  refine ⟨c,cp,k,v,tar,closedSrc,reads,?_,?_⟩
  · intro p hp
    have pr:=inv p (AW hp)
    exact ⟨⟨pr.1,mem_univ _⟩,pr.2.2.1,readBack p hp⟩
  · exact the_same_actual_finite_meridian_gives_its_regular_reflection_one_cofinal_log_collar_without_changing_its_old_normalized_end_label
      T e k b c (|κ| * B) cp tar oldRoom oldRead (fun q=>κ*u q) bnd closedSrc
        (fun q hq=>congrArg Prod.fst (reads q hq))

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_same_bounded_uncut_material_roof_gives_the_actual_cofinal_reflecting_collar_with_its_genuine_original_radial_and_angular_reader
