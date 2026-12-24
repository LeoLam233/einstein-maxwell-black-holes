import C30RSeatSpin.OriginalPhysicalTheSameFiniteCorotatingMeridianSuppliesOneLiteralOpenRegularCollarOnTheActualOrbitR3
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Once every true local co-rotating meridian has the same bounded
root iff, its original material time labels and its regular radial
derivative patch over the finite cover of the actual compact end. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem c30rTod2_the_actual_locally_unique_corotating_material_roofs_patch_on_one_whole_positive_radial_product
    {Y:Type*}[TopologicalSpace Y][CompactSpace Y][Nonempty Y]
    (F:(ℝ×Y)→ℝ→ℝ)(κ B:ℝ)
    (localRooms:∀y:Y,∃ O:Set Y,IsOpen O ∧ y∈O ∧
      ∃d>0,∃v:ℝ×Y→ℝ,
      let U:=Ioo (0:ℝ) d×ˢO
      ContinuousOn v U ∧ ∀p∈U,v p∈Icc (-B) B ∧
        (∀t∈Icc (-B) B,t=F p t↔t=v p) ∧
        (∃D>0,HasDerivAt (fun r:ℝ=>r*Real.cosh (κ*v (r,p.2))) D p.1)) :
    ∃d>0,∃h:ℝ×Y→ℝ,
      let U:=Ioo (0:ℝ) d×ˢ(univ:Set Y)
      ContinuousOn h U ∧ ∀p∈U,h p∈Icc (-B) B ∧
        (∀t∈Icc (-B) B,t=F p t↔t=h p) ∧
        (∃D>0,HasDerivAt (fun r:ℝ=>r*Real.cosh (κ*h (r,p.2))) D p.1):=by
  classical
  choose O Oo yO d dp v vc price using localRooms
  obtain ⟨J,covers⟩:=isCompact_univ.elim_finite_subcover O Oo
    (fun y _=>mem_iUnion.mpr ⟨y,yO y⟩)
  have hit(y:Y):∃ i∈J,y∈O i:=by
    obtain ⟨i,hi⟩:=mem_iUnion.mp (covers (mem_univ y))
    obtain ⟨j,hj⟩:=mem_iUnion.mp hi
    exact ⟨i,j,hj⟩
  let I:=J.image d
  have Jn:J.Nonempty:=by
    obtain ⟨i,hi,_⟩:=hit (Classical.choice (inferInstance:Nonempty Y))
    exact ⟨i,hi⟩
  have In:I.Nonempty:=Jn.image d
  let δ:=I.min' In
  have δpos:0<δ:=by
    obtain ⟨i,_,ie⟩:=Finset.mem_image.mp (I.min'_mem In)
    change 0<I.min' In
    rw [←ie]
    exact dp i
  have δle(i:Y)(ij:i∈J):δ≤d i:=I.min'_le _ (Finset.mem_image.mpr ⟨i,ij,rfl⟩)
  let W:=Ioo (0:ℝ) δ×ˢ(univ:Set Y)
  have localAt(i:Y)(ij:i∈J)(p:ℝ×Y)(pw:p∈W)(hi:p.2∈O i):
      p∈Ioo (0:ℝ) (d i)×ˢO i:=⟨⟨pw.1.1,pw.1.2.trans_le (δle _ ij)⟩,hi⟩
  have rt(p:↥W):∃ t:ℝ,t∈Icc (-B) B ∧ t=F p t:=by
    obtain ⟨i,ij,hi⟩:=hit p.val.2
    have a:=price i p.val (localAt i ij p.val p.property hi)
    exact ⟨v i p.val,a.1,(a.2.1 _ a.1).mpr rfl⟩
  let h(p:ℝ×Y):ℝ:=if pw:p∈W then (rt ⟨p,pw⟩).choose else 0
  have root(p:ℝ×Y)(pw:p∈W):h p∈Icc (-B) B ∧ h p=F p (h p):=by
    unfold h
    rw [dif_pos pw]
    exact (rt ⟨p,pw⟩).choose_spec
  have eq(i:Y)(ij:i∈J)(p:ℝ×Y)(pw:p∈W)(hi:p.2∈O i):h p=v i p:=
    ((price i p (localAt i ij p pw hi)).2.1 _ (root p pw).1).mp (root p pw).2
  have Wo:IsOpen W:=isOpen_Ioo.prod isOpen_univ
  refine ⟨δ,δpos,h,?_,?_⟩
  · intro p pw
    obtain ⟨i,ij,hi⟩:=hit p.2
    have vp:ContinuousAt (v i) p:=(vc i p (localAt i ij p pw hi)).continuousAt
      ((isOpen_Ioo.prod (Oo i)).mem_nhds (localAt i ij p pw hi))
    have close:h=ᶠ[𝓝 p] v i:=by
      filter_upwards [Wo.mem_nhds pw, ((Oo i).preimage continuous_snd).mem_nhds hi] with q qw qO
      exact eq i ij q qw qO
    exact (vp.congr_of_eventuallyEq close).continuousWithinAt
  · intro p pw
    obtain ⟨i,ij,hi⟩:=hit p.2
    have b:=price i p (localAt i ij p pw hi)
    refine ⟨(root p pw).1,?_,?_⟩
    · intro t ht
      rw [eq i ij p pw hi]
      exact b.2.1 t ht
    · obtain ⟨D,Dp,Dh⟩:=b.2.2
      refine ⟨D,Dp,Dh.congr_of_eventuallyEq ?_⟩
      filter_upwards [Ioo_mem_nhds pw.1.1 pw.1.2] with r hr
      rw [eq i ij (r,p.2) ⟨hr,mem_univ _⟩ hi]

/-- Moving the stationary label forward by its own height and reading the
unique material root are inverse operations on the same actual deep log
product. This explicitly covers each original stationary label, not merely
the labels along a subsequence or one meridian. -/
theorem c30rTod2_the_same_actual_whole_corotating_root_reads_every_stationary_label_and_its_own_material_inverse
    {Y:Type*}[TopologicalSpace Y]
    (P:ℝ→Y→Y)(zero:∀y,P 0 y=y)(add:∀s t y,P (s+t) y=P s (P t y))
    (f h:ℝ×Y→ℝ)(B b d:ℝ)(deep:Real.exp (-b)≤d):
    let V:=Ioi b×ˢ(univ:Set Y)
    let U:=Ioo (0:ℝ) d×ˢ(univ:Set Y)
    let k:=fun z:ℝ×Y=>(Real.exp (-z.1),z.2)
    let a:=fun z:ℝ×Y=>(z.1,P (f z) z.2)
    let v:=h∘k
    let r:=fun z:ℝ×Y=>(z.1,P (-v z) z.2)
    ContinuousOn h U →
    (∀z∈V,f z∈Icc (-B) B) →
    (∀p∈U,h p∈Icc (-B) B ∧
      ∀t∈Icc (-B) B,t=f (-Real.log p.1,P (-t) p.2)↔t=h p) →
    ContinuousOn v V ∧ EqOn (v∘a) f V ∧ EqOn (f∘r) v V :=by
  intro V U k a v r hc bound price
  have ku:MapsTo k V U:=fun z hz=>
    ⟨⟨Real.exp_pos _,(Real.exp_lt_exp.mpr (neg_lt_neg hz.1)).trans_le deep⟩,mem_univ _⟩
  have au:MapsTo a V V:=fun z hz=>⟨hz.1,mem_univ _⟩
  have kc:Continuous k:=(Real.continuous_exp.comp continuous_fst.neg).prodMk continuous_snd
  refine ⟨hc.comp kc.continuousOn ku,?_,?_⟩
  · intro z hz
    have q:=price (k (a z)) (ku (au hz))
    have computed:f (-Real.log (k (a z)).1,P (-f z) (k (a z)).2)=f z:=by
      change f (-Real.log (Real.exp (-z.1)),P (-f z) (P (f z) z.2))=f z
      rw [Real.log_exp,neg_neg,←add,neg_add_cancel,zero,Prod.eta]
    exact ((q.2 (f z) (bound z hz)).mp computed.symm).symm
  · intro z hz
    have q:=price (k z) (ku hz)
    have eq: h (k z)=f (-Real.log (k z).1,P (-h (k z)) (k z).2):=(q.2 _ q.1).mpr rfl
    change f (z.1,P (-h (k z)) z.2)=h (k z)
    change h (k z)=f (-Real.log (Real.exp (-z.1)),P (-h (k z)) z.2) at eq
    rw [Real.log_exp,neg_neg] at eq
    exact eq.symm

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_actual_locally_unique_corotating_material_roofs_patch_on_one_whole_positive_radial_product
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_same_actual_whole_corotating_root_reads_every_stationary_label_and_its_own_material_inverse
