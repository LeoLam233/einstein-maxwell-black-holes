import C30RSeatSpin.OriginalPhysicalTheSameUncutZeroGraphPaysItsCanonicalGaussLapseAndAllItsOriginalCountedTailsR2

/-! Attach only the selected actual positive-gravity members of the
original log book, not a new angular atlas or modified end. The topological
radial coordinate is literally exp of negative original depth; later
regular signed graphs are free to use their own measured regular normal. -/
namespace EMClassification.Tod4
open Set Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private def originalFiniteInverseLogRadius (b:ℝ) : Ioi b≃ₜIoo (0:ℝ) (Real.exp (-b)) := by
  let f (s:Ioi b):Ioo (0:ℝ) (Real.exp (-b)) :=
    ⟨Real.exp (-s.val),Real.exp_pos _,Real.exp_lt_exp.mpr (neg_lt_neg s.property)⟩
  let g (r:Ioo (0:ℝ) (Real.exp (-b))):Ioi b :=
    ⟨-Real.log r.val,by
      have h := Real.exp_lt_exp.mp (show Real.exp (Real.log r.val)<Real.exp (-b) by
        rw [Real.exp_log r.property.1]
        exact r.property.2)
      change b < -Real.log r.val
      linarith only [h]⟩
  have gc : Continuous (fun r:Ioo (0:ℝ) (Real.exp (-b))=>Real.log r.val) :=
    continuous_iff_continuousAt.mpr (fun r=>(Real.continuousAt_log r.property.1.ne').comp continuous_subtype_val.continuousAt)
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro s
    apply Subtype.ext
    change -Real.log (Real.exp (-s.val))=s.val
    rw [Real.log_exp,neg_neg]
  · intro r
    apply Subtype.ext
    change Real.exp (-(-Real.log r.val))=r.val
    rw [neg_neg,Real.exp_log r.property.1]
  · exact ((Real.continuous_exp.comp continuous_subtype_val.neg).subtype_mk _)
  · exact gc.neg.subtype_mk _

theorem c30rTod2_the_original_logarithmic_book_supplies_the_literal_finite_radial_products_and_all_its_closed_small_cuts
    {Q I J:Type*}[TopologicalSpace Q]{Y:J→Type*}[∀j,TopologicalSpace (Y j)]
    (C:ActualGraphNativeLogClockCollars Q I) (idx:J→I)(inj:Injective idx)
    (e:∀j,OpenPartialHomeomorph Q (ℝ×Y j))(a b:J→ℝ)
    (kt:∀j,(e j).target=Ioi (a j)×ˢ(univ:Set (Y j)))
    (late:∀j,a j<b j)(start:∀j,C.start (idx j)≤b j)
    (room:∀j,(C.room (idx j):Set Q)=(e j).source)
    (depth:∀j,C.depth (idx j)=fun q=>(e j q).1):
    let U(j:J):=C.above (idx j) (b j)
    let L(j:J):=Real.exp (-(b j))
    (∀j,0<L j) ∧ Pairwise (fun i j=>Disjoint (U i:Set Q) (U j)) ∧
    ∃reading:∀j,U j≃ₜY j×Ioo (0:ℝ) (L j),
      (∀j q,(reading j q).1=(e j q.val).2 ∧ (reading j q).2.val=Real.exp (-(e j q.val).1)) ∧
      ∀j s,0<s→s<L j→IsClosed {q:Q|∃hq:q∈U j,(reading j ⟨q,hq⟩).2.val≤s}:=by
  intro U L
  have sub (j:J) : (U j:Set Q)⊆(e j).source := by
    intro q h
    exact room j ▸ h.1
  have data (j:J) : ∃ f:U j≃ₜY j×Ioo (0:ℝ) (L j),
      ∀q,(f q).1=(e j q.val).2 ∧ (f q).2.val=Real.exp (-(e j q.val).1) := by
    let k:OpenPartialHomeomorph Q (ℝ×Y j):=(e j).restrOpen (U j) (U j).isOpen
    have ks:k.source=(U j:Set Q):=by
      change (e j).source∩(U j:Set Q)=_
      exact inter_eq_right.mpr (sub j)
    have tar:k.target=Ioi (b j)×ˢ(univ:Set (Y j)):=by
      ext z
      constructor
      · rintro ⟨hy,h⟩
        have hd : b j<C.depth (idx j) ((e j).symm z):=h.2
        rw [depth j] at hd
        change b j<(e j ((e j).symm z)).1 at hd
        rw [(e j).right_inv hy] at hd
        exact ⟨hd,mem_univ _⟩
      · intro hz
        have zt:z∈(e j).target:=by rw [kt j];exact ⟨(late j).trans hz.1,mem_univ _⟩
        refine ⟨zt,?_,?_⟩
        · rw [room j];exact (e j).map_target zt
        · rw [depth j]
          change b j<(e j ((e j).symm z)).1
          rw [(e j).right_inv zt]
          exact hz.1
    let f := ((Homeomorph.setCongr ks.symm).trans k.toHomeomorphSourceTarget).trans
      (Homeomorph.setCongr tar)
    let g := (Homeomorph.Set.prod (Ioi (b j)) (univ:Set (Y j))).trans
      ((originalFiniteInverseLogRadius (b j)).prodCongr (Homeomorph.Set.univ (Y j)))
    let reading := (f.trans g).trans (Homeomorph.prodComm _ _)
    exact ⟨reading,fun _=>⟨rfl,rfl⟩⟩
  classical
  choose reading reads using data
  refine ⟨fun _=>Real.exp_pos _,?_,reading,reads,?_⟩
  · intro i j diff
    exact (C.separate _ _ (fun h=>diff (inj h))).mono (fun _ h=>h.1) (fun _ h=>h.1)
  · intro j s sp sl
    have lateS : b j < -Real.log s := by
      have h := Real.exp_lt_exp.mp (show Real.exp (Real.log s)<Real.exp (-(b j)) by
        rw [Real.exp_log sp];exact sl)
      linarith only [h]
    have close:=C.closedHigh (idx j) (-Real.log s) ((start j).trans lateS.le)
    have exactSet : {q:Q|∃hq:q∈U j,(reading j ⟨q,hq⟩).2.val≤s}=
        (C.room (idx j):Set Q)∩(C.depth (idx j)) ⁻¹' Ici (-Real.log s) := by
      ext q
      constructor
      · rintro ⟨hq,hr⟩
        have h1:=hr
        rw [(reads j ⟨q,hq⟩).2] at h1
        have h2 := Real.exp_le_exp.mp (show Real.exp (-(e j q).1)≤Real.exp (Real.log s) by
          rw [Real.exp_log sp];exact h1)
        refine ⟨hq.1,?_⟩
        change -Real.log s≤C.depth (idx j) q
        rw [depth j]
        linarith only [h2]
      · rintro ⟨hq,hr⟩
        have old : -Real.log s≤C.depth (idx j) q:=hr
        have qu:q∈U j:=⟨hq,lateS.trans_le old⟩
        refine ⟨qu,?_⟩
        rw [(reads j ⟨q,qu⟩).2,←Real.exp_log sp]
        rw [depth j] at old
        exact Real.exp_le_exp.mpr (by linarith only [old])
    rw [exactSet]
    exact close

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_original_logarithmic_book_supplies_the_literal_finite_radial_products_and_all_its_closed_small_cuts
