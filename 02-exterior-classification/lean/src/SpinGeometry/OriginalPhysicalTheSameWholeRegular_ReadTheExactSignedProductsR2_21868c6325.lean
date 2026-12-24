import C30RSeatSpin.OriginalPhysicalTheSameAttachedFiniteFacesGiveTheTrueSignedHeightAndTheLiteralOriginalOrbitOnItsPositiveHalfR2
import C30RSeatSpin.OriginalPhysicalTheSameSignedFiniteOrbitProductsAreOpenRoomsOfTheActualDoubleWithTheirExactOriginalAngles

/-! Attach the actual regular, co-rotating product, not the raw stationary
angular label at radius zero. The signed product charts of the resulting
topological double retain each original angular coordinate and their
exact physical radius (with only the one cutoff scale of that face). -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology TopologicalSpace SpinEnd
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

private def trueRegularExponentialProductRadius (b:ℝ):Ioi b≃ₜIoo (0:ℝ) (Real.exp (-b)) where
  toFun t:=⟨Real.exp (-t.val),Real.exp_pos _,Real.exp_lt_exp.mpr (neg_lt_neg t.property)⟩
  invFun r:=⟨-Real.log r.val,by
    have rr:=Real.exp_lt_exp.mp (show Real.exp (Real.log r.val)<Real.exp (-b) from
      (Real.exp_log r.property.1).symm ▸ r.property.2)
    change b< -Real.log r.val
    linarith only [rr]⟩
  left_inv t:=Subtype.ext (by change -Real.log (Real.exp (-t.val))=t.val;rw [Real.log_exp,neg_neg])
  right_inv r:=Subtype.ext (by change Real.exp (-(-Real.log r.val))=r.val;rw [neg_neg,Real.exp_log r.property.1])
  continuous_toFun:=(Real.continuous_exp.comp continuous_subtype_val.neg).subtype_mk _
  continuous_invFun:=by
    have C:Continuous (fun r:Ioo (0:ℝ) (Real.exp (-b))=>Real.log r.val):=
      continuous_iff_continuousAt.mpr (fun r=>(Real.continuousAt_log r.property.1.ne').comp continuous_subtype_val.continuousAt)
    exact C.neg.subtype_mk _

def c30rTod2TheTrueRegularPositiveProductOfItsOwnCofinalLogCollar
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y](W:ActualTopologicalProductCollar Q Y):
    W.U≃ₜY×Ioo (0:ℝ) (Real.exp (-W.lower)):=
  W.coordinates.trans ((Homeomorph.refl Y).prodCongr (trueRegularExponentialProductRadius W.lower))

private theorem actualSmallNormalizedBoundaryProfileImpliesRegularRadiusBelowOneCut
    (a:ℝ)(ap:0<a)(r:ℝ)(hr:actualSpinOnePhysicalBoundaryHeightProfile a r<1/2):r<a:=by
  by_contra! ra
  have d:0<2*a:=mul_pos (by norm_num) ap
  let θ:=Real.smoothTransition (r/a-1)
  have θn:0≤θ:=Real.smoothTransition.nonneg _
  have θu:θ≤1:=Real.smoothTransition.le_one _
  have rz:(1/2:ℝ)≤r/(2*a):=(le_div_iff₀ d).mpr (by linarith only [ra])
  change (1-θ)*(r/(2*a))+θ<1/2 at hr
  have m:=mul_le_mul_of_nonneg_left rz (sub_nonneg.mpr θu)
  linarith only [θn,m,hr]

theorem c30rTod2_the_same_actual_regular_finite_collars_attach_the_original_orbit_and_supply_the_whole_reflecting_angular_products
    {Q I Ω:Type*}[TopologicalSpace Q][T2Space Q][Fintype I][TopologicalSpace Ω][CompactSpace Ω]
    (Y:I→Type*)[∀i,TopologicalSpace (Y i)][∀i,T2Space (Y i)]
    (W:∀i,ActualTopologicalProductCollar Q (Y i))
    (sep:Pairwise fun i j=>Disjoint ((W i).U:Set Q) ((W j).U:Set Q))
    (ang:∀i,Y i≃ₜΩ)(a:I→ℝ)(ap:∀i,0<a i)(small:∀i,2*a i<Real.exp (-(W i).lower)):
    let U:=fun i=>(W i).U
    let L:=fun i=>Real.exp (-(W i).lower)
    let charts:=fun i=>c30rTod2TheTrueRegularPositiveProductOfItsOwnCofinalLogCollar (W i)
    let D:=theSameActualRegularFiniteFaceAttachment U L charts sep
    let V:=fun i=>range (D.collar i)
    let room (i:I):V i≃ₜY i×Ico (0:ℝ) (L i):=(D.collar_openEmbedding i).isEmbedding.toHomeomorph.symm
    let original (i:I):V i≃ₜΩ×Ico (0:ℝ) (L i):=(room i).trans ((ang i).prodCongr (Homeomorph.refl _))
    let b:=actualSpinOriginalFiniteCompactBoundaryHeight V L a original
    let X:=ActualSpinCompactHeightDouble b
    let r:=actualSpinSignedCompactHeightDouble b
    let ρ:=actualSpinTrueCompactHeightDoubleReflection b
    let Pos:Set X:={x|0<r x}
    ∃E:Pos≃ₜQ,
      (∀q:Q,actualSpinProjectCompactHeightDouble b (E.symm q).val=D.old q) ∧
      ∃Jroom:I→Set X,(∀i,IsOpen (Jroom i)) ∧
        (∀x,r x∈Ioo (-(1/2:ℝ)) (1/2)→∃i,x∈Jroom i) ∧
        ∃J:∀i,Jroom i≃ₜY i×Ioo (-(1/2:ℝ)) (1/2),
          (∀i x,(J i x).2.val=r x.val) ∧
          (∀i (x:Jroom i),∃h:actualSpinProjectCompactHeightDouble b x.val∈V i,
            (J i x).1=(room i ⟨actualSpinProjectCompactHeightDouble b x.val,h⟩).1 ∧
            (room i ⟨actualSpinProjectCompactHeightDouble b x.val,h⟩).2.val=2*a i*|r x.val|) ∧
          (∀i (x:Jroom i),ρ x.val∈Jroom i) ∧
          ∀i (x:Jroom i) (hx:ρ x.val∈Jroom i),
            (J i ⟨ρ x.val,hx⟩).1=(J i x).1 ∧ (J i ⟨ρ x.val,hx⟩).2.val= -(J i x).2.val :=by
  classical
  intro U L charts D V room original b X r ρ Pos
  have Lp(i:I):0<L i:=Real.exp_pos _
  have close(i:I):∃d:ℝ,0<d ∧ ∀x:ℝ,0<x→x<d→
      IsClosed {q:Q|∃h:q∈U i,((charts i) ⟨q,h⟩).2.val≤x}:=by
    refine ⟨L i,Lp i,?_⟩
    intro x xp xl
    have ht:(W i).lower< -Real.log x:=by
      have ct:=Real.exp_lt_exp.mp (show Real.exp (Real.log x)<L i by rw [Real.exp_log xp]; exact xl)
      linarith only [ct]
    have closed:=(W i).closedTail (-Real.log x) ht
    have eq:{q:Q|∃h:q∈U i,(charts i ⟨q,h⟩).2.val≤x}=
        {q:Q|∃h:q∈U i,-Real.log x≤((W i).coordinates ⟨q,h⟩).2.val}:=by
      ext q
      constructor
      · rintro ⟨hq,h⟩
        change Real.exp (-((W i).coordinates ⟨q,hq⟩).2.val)≤x at h
        have e:=Real.exp_le_exp.mp (show Real.exp (-((W i).coordinates ⟨q,hq⟩).2.val)≤Real.exp (Real.log x) by rwa [Real.exp_log xp])
        exact ⟨hq,by linarith only [e]⟩
      · rintro ⟨hq,h⟩
        refine ⟨hq,?_⟩
        change Real.exp (-((W i).coordinates ⟨q,hq⟩).2.val)≤x
        rw [←Real.exp_log xp]
        exact Real.exp_le_exp.mpr (by linarith only [h])
    rwa [eq]
  letI:T2Space D.Space:=
    the_same_physical_closed_regular_cuts_make_the_attachment_of_all_actual_finite_angular_faces_hausdorff U L Lp charts sep close
  obtain ⟨_,_,_,_,linear,E,read⟩:=
    the_same_actual_finite_gravity_angular_attachment_supplies_the_single_original_boundary_height_and_an_exact_positive_half_orbit_reader
      U L a Lp ap small charts sep ang close
  have vopen(i:I):IsOpen (V i):=(D.collar_openEmbedding i).isOpen_range
  have vdisj:Pairwise fun i j=>Disjoint (V i) (V j):=fun i j h=>D.distinct_collar_ranges h
  have rr(i:I)(q:V i):(original i q).2.val=(room i q).2.val:=rfl
  obtain ⟨Jroom,jo,_disj,jcov,J,jread⟩:=
    the_same_true_finite_half_overlap_registers_its_actual_signed_angular_products_as_open_rooms_of_the_original_double
      Y V vopen L a ap small vdisj original room rr
  let pr:=actualSpinProjectCompactHeightDouble b
  have projr(x:X):pr (ρ x)=pr x:=rfl
  have odd(x:X):r (ρ x)= -r x:=rfl
  have fit(i:I)(p:Jroom i):r p.val∈Ioo (-(1/2:ℝ)) (1/2):=by
    have t:(J i p).2.val=r p.val:=(jread i p).1
    rw [←t]
    exact (J i p).2.property
  have keep(i:I)(p:Jroom i):ρ p.val∈Jroom i:=by
    have inside:r (ρ p.val)∈Ioo (-(1/2:ℝ)) (1/2):=by
      rw [odd]
      exact ⟨by linarith only [(fit i p).2],by linarith only [(fit i p).1]⟩
    obtain ⟨k,hk⟩:=jcov (ρ p.val) inside
    obtain ⟨e,_⟩:=(jread i p).2
    obtain ⟨e',_⟩:=(jread k ⟨ρ p.val,hk⟩).2
    have eq:k=i:=by
      by_contra neq
      apply (Set.disjoint_left.mp (vdisj neq)) e'
      change pr (ρ p.val)∈V i
      rw [projr]
      exact e
    rwa [eq] at hk
  refine ⟨E,read,Jroom,jo,jcov,J,(fun i x=>(jread i x).1),?_,keep,?_⟩
  · intro i p
    obtain ⟨m,ma⟩:=(jread i p).2
    refine ⟨m,ma,?_⟩
    let t:=(room i ⟨pr p.val,m⟩).2.val
    let H:=fun j=>actualSpinOneOriginalCompactBoundaryHeight (V j) (L j) (a j) (original j)
    have sumEq:b (pr p.val)=H i (pr p.val):=by
      change 1-Finset.univ.sum (fun j:I=>1-H j (pr p.val))=H i (pr p.val)
      rw [Finset.sum_eq_single i]
      · ring
      · intro j _ ji
        have off:pr p.val∉V j:=fun jh=>(Set.disjoint_left.mp (vdisj ji)) jh m
        dsimp only [H,actualSpinOneOriginalCompactBoundaryHeight]
        rw [dif_neg off,sub_self]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    have form:H i (pr p.val)=actualSpinOnePhysicalBoundaryHeightProfile (a i) t:=by
      dsimp only [H,actualSpinOneOriginalCompactBoundaryHeight]
      rw [dif_pos m,rr i ⟨pr p.val,m⟩]
    have absval:|r p.val|=b (pr p.val):=p.val.property
    have half:|r p.val|<1/2:=abs_lt.mpr (fit i p)
    have smallt:t<a i:=actualSmallNormalizedBoundaryProfileImpliesRegularRadiusBelowOneCut
      (a i) (ap i) t (by rwa [←form,←sumEq,←absval])
    have k:=linear i (pr p.val) m smallt.le
    have eq:|r p.val|=t/(2*a i):=absval.trans k
    have pos:0<2*a i:=mul_pos (by norm_num) (ap i)
    have ans:= (eq_div_iff pos.ne').mp eq
    change t=2*a i*|r p.val|
    exact ans.symm.trans (mul_comm _ _)
  · intro i p hp
    refine ⟨?_,?_⟩
    · obtain ⟨h,hi⟩:=(jread i p).2
      obtain ⟨h',hi'⟩:=(jread i ⟨ρ p.val,hp⟩).2
      exact hi'.trans hi.symm
    · calc (J i ⟨ρ p.val,hp⟩).2.val=r (ρ p.val):=(jread i ⟨ρ p.val,hp⟩).1
           _= -r p.val:=odd p.val
           _= -(J i p).2.val:=congrArg Neg.neg (jread i p).1.symm

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_same_actual_regular_finite_collars_attach_the_original_orbit_and_supply_the_whole_reflecting_angular_products
