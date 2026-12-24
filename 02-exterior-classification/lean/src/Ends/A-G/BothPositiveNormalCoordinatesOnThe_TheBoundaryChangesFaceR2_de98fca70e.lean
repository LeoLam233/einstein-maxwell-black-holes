import C30RSeatEndsCornerProductRadiusCoversOneWholePositiveRoom
open Filter Function Set Metric Topology
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option maxHeartbeats 0

/-- A STRICT increasing height, but a possibly changing face, on a true
closed radial interval. The simultaneous conditions at s=0 are important:
u·v=0 alone would always admit u=0, even if b(0,y)<0, which would pick
a point on a wrong half-axis. -/
theorem the_positive_section_equation_has_one_continuous_pair_on_its_closed_normal_product_including_the_actual_axis_switch
    {Y:Type*}[TopologicalSpace Y](b:ℝ×Y→ℝ)(V:Set Y)(a δ:ℝ)(ap:0<a)(dp:0<δ)
    (bc:ContinuousOn b (Icc (0:ℝ) a ×ˢ V))
    (strict:∀y∈V,StrictMonoOn (fun u:ℝ=>b (u,y)) (Icc 0 a))
    (top:∀y∈V,δ<a*b (a,y)):
    let X:=↥(Ico (0:ℝ) δ)×↥V
    ∃u v:X→ℝ,Continuous u ∧ Continuous v ∧
      ∀z:X,let y:=z.2.val;let s:=z.1.val
        u z∈Ico 0 a ∧ 0≤v z ∧ v z=b (u z,y) ∧ u z*v z=s ∧
        (0<s→0<u z ∧ 0<v z) ∧
        (s=0→((u z=0 ∧ v z=b (0,y)) ∨ (v z=0 ∧ b (u z,y)=0))) ∧
        ∀x∈Icc (0:ℝ) a,0≤b (x,y)→x*b (x,y)=s→x=u z:=by
  classical
  intro X
  let A:=↥(Icc (0:ℝ) a)
  letI :CompactSpace A:=isCompact_iff_compactSpace.mp isCompact_Icc
  have bcy(y:Y)(yv:y∈V):ContinuousOn (fun x:ℝ=>b (x,y)) (Icc 0 a):=
    bc.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx=>⟨hx,yv⟩)
  have a0:(0:ℝ)∈Icc 0 a:=left_mem_Icc.mpr ap.le
  have a1:a∈Icc (0:ℝ) a:=right_mem_Icc.mpr ap.le
  have select(z:X):∃x:A,0≤b (x.val,z.2.val) ∧ x.val*b (x.val,z.2.val)=z.1.val:=by
    let y:=z.2.val;let s:=z.1.val
    have high:0<b (a,y):=pos_of_mul_pos_right (dp.trans (top y z.2.property)) ap.le
    by_cases empty:s=0
    · by_cases nonneg:0≤b (0,y)
      · exact ⟨⟨0,a0⟩,nonneg,(zero_mul _).trans empty.symm⟩
      · have cut:(0:ℝ)∈Icc (b (0,y)) (b (a,y)):=⟨(lt_of_not_ge nonneg).le,high.le⟩
        obtain ⟨x,hx,h⟩:=intermediate_value_Icc ap.le (bcy y z.2.property) cut
        have eq:b (x,y)=0:=h
        exact ⟨⟨x,hx⟩,eq.ge,by change x*b (x,y)=s;rw [eq,mul_zero,empty]⟩
    · have sp:0<s:=lt_of_le_of_ne z.1.property.1 (Ne.symm empty)
      let P:=fun x:ℝ=>x*b (x,y)
      have pc:ContinuousOn P (Icc 0 a):=continuousOn_id.mul (bcy y z.2.property)
      have cut:s∈Icc (P 0) (P a):=⟨by simpa only [P,zero_mul] using sp.le,(z.1.property.2.trans (top _ z.2.property)).le⟩
      obtain ⟨x,hx,h⟩:=intermediate_value_Icc ap.le pc cut
      have eq:x*b (x,y)=s:=h
      exact ⟨⟨x,hx⟩,(pos_of_mul_pos_right (eq.symm ▸ sp) hx.1).le,eq⟩
  choose u positive root using select
  have uniq(z:X)(v:A)(pos:0≤b (v.val,z.2.val))(s:v.val*b (v.val,z.2.val)=z.1.val):v=u z:=by
    let y:=z.2.val
    have inc(x w:A)(nonneg:0≤b (x.val,y))(lt:x.val<w.val):x.val*b (x.val,y)<w.val*b (w.val,y):=by
      have bt:=strict y z.2.property x.property w.property lt
      have wp:0<w.val:=x.property.1.trans_lt lt
      exact (mul_le_mul_of_nonneg_right lt.le nonneg).trans_lt (mul_lt_mul_of_pos_left bt wp)
    apply Subtype.ext
    rcases lt_trichotomy v.val (u z).val with lt|eq|gt
    · have bad:=inc v (u z) pos lt;rw [s,root z] at bad;exact (lt_irrefl _ bad).elim
    · exact eq
    · have bad:=inc (u z) v (positive z) gt;rw [s,root z] at bad;exact (lt_irrefl _ bad).elim
  let B:=fun z:X×A=>b (z.2.val,z.1.2.val)
  have cB:Continuous B:=by
    let I:=fun z:X×A=>(z.2.val,z.1.2.val)
    have ci:Continuous I:=(continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    exact (bc.comp_continuous ci (fun z=>⟨z.2.property,z.1.2.property⟩))
  let T:=fun z:X×A=>z.2.val*B z-z.1.1.val
  have tc:Continuous T:=((continuous_subtype_val.comp continuous_snd).mul cB).sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have uc:Continuous u:=by
    apply continuous_iff_isClosed.mpr
    intro L cl
    let F:Set (X×A):=(T ⁻¹' ({0}:Set ℝ) ∩ B ⁻¹' (Ici 0)) ∩ Prod.snd ⁻¹' L
    have cf:IsClosed F:=((isClosed_singleton.preimage tc).inter (isClosed_Ici.preimage cB)).inter (cl.preimage continuous_snd)
    have eq:u ⁻¹' L=Prod.fst '' F:=by
      ext z
      constructor
      · intro l;exact ⟨(z,u z),⟨⟨sub_eq_zero.mpr (root z),positive z⟩,l⟩,rfl⟩
      · rintro ⟨⟨z',v⟩,⟨⟨eq,p⟩,l⟩,same⟩
        change z'=z at same;subst z'
        have id:=uniq z v p (sub_eq_zero.mp eq)
        change u z∈L
        change v∈L at l
        exact id ▸ l
    rw [eq];exact isClosedMap_fst_of_compactSpace _ cf
  let U:=fun z:X=>(u z).val;let V':=fun z:X=>B (z,u z)
  refine ⟨U,V',continuous_subtype_val.comp uc,cB.comp (continuous_id.prodMk uc),?_⟩
  intro z
  have interior:(u z).val<a:=lt_of_le_of_ne (u z).property.2 (by
    intro eq
    have q:=root z
    rw [eq] at q
    exact (lt_irrefl _ ((z.1.property.2.trans (top _ z.2.property)).trans_eq q)))
  refine ⟨⟨(u z).property.1,interior⟩,positive z,rfl,root z,?_,?_,?_⟩
  · intro p
    have h:0<(u z).val*b ((u z).val,z.2.val):=(root z).symm ▸ p
    exact ⟨pos_of_mul_pos_left h (positive z),pos_of_mul_pos_right h (u z).property.1⟩
  · intro zero
    rcases mul_eq_zero.mp ((root z).trans zero) with first|second
    · exact Or.inl ⟨first,congrArg (fun t=>b (t,z.2.val)) first⟩
    · exact Or.inr ⟨second,second⟩
  · intro x hx pos eq
    exact congrArg Subtype.val (uniq z ⟨x,hx⟩ pos eq)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_section_equation_has_one_continuous_pair_on_its_closed_normal_product_including_the_actual_axis_switch
