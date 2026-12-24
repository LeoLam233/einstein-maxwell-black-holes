import C30RSeatSpin.OriginalPhysicalTheActualPositiveGravityLogLabelsSupplyTheLiteralRadialProductsForTheSameFiniteAttachmentR2
import C30RSeatSpin.OriginalPhysicalTheSameActualFiniteMeridianGivesARegularLogCollarCofinalWithItsOriginalNormalizedEnd

/-! The earlier raw topological collar in the regular finite attachment
is the actual closed-log original tail: it is not additional geometric
data. Here its angular and numerical log readers are literal. -/
namespace EMClassification.Tod4
open Set Function Topology TopologicalSpace
open Tod3.SpinEnd Tod3.SpinObstruction
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem c30rTod2_the_same_original_closed_log_roster_itself_pays_the_topological_collar_before_its_final_regular_recut
    {Q I Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (C:ActualGraphNativeLogClockCollars Q I)(i:I)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(b:ℝ)(start:C.start i≤b)
    (eq:(C.room i:Set Q)=e.source)
    (depth:C.depth i=fun p=>(e p).1)
    (deep:∀s>b,∀y:Y,(s,y)∈e.target):
    ∃T:ActualTopologicalProductCollar Q Y,
      T.lower=b ∧ (∀q:Q,q∈T.U↔q∈e.source∧b<(e q).1) ∧
      ∀q:T.U,(T.coordinates q).1=(e q.val).2 ∧ (T.coordinates q).2.val=(e q.val).1:=by
  let U:=C.above i b
  have src(q:Q):q∈U↔q∈e.source∧b<(e q).1:=by
    change (q∈(C.room i:Set Q) ∧ b<C.depth i q) ↔ _
    rw [eq,depth]
  let k:=e.restrOpen U U.isOpen
  have ks:k.source=(U:Set Q):=by
    change e.source∩(U:Set Q)=_
    exact inter_eq_right.mpr (fun q h=>((src q).mp h).1)
  have kt:k.target=Ioi b×ˢ(univ:Set Y):=by
    ext z
    change z∈e.target∩e.symm ⁻¹' (U:Set Q) ↔ _
    constructor
    · rintro ⟨zt,zU⟩
      have h:=((src (e.symm z)).mp zU).2
      rw [e.right_inv zt] at h
      exact ⟨h,mem_univ _⟩
    · intro zT
      have zt:=deep z.1 zT.1 z.2
      refine ⟨zt,(src (e.symm z)).mpr ⟨e.map_target zt,?_⟩⟩
      rw [e.right_inv zt]
      exact zT.1
  let q₀ : U≃ₜ Ioi b×ˢ(univ:Set Y):=
    ((Homeomorph.setCongr ks.symm).trans k.toHomeomorphSourceTarget).trans (Homeomorph.setCongr kt)
  let q₁ : U≃ₜ Y×Ioi b:=q₀.trans ((Homeomorph.Set.prod (Ioi b) (univ:Set Y)).trans
    (((Homeomorph.refl (Ioi b)).prodCongr (Homeomorph.Set.univ Y)).trans (Homeomorph.prodComm _ _)))
  have qa(q:U):(q₁ q).1=(e q.val).2 ∧ (q₁ q).2.val=(e q.val).1:=⟨rfl,rfl⟩
  have close : ∀l>b,IsClosed {q:Q|∃hq:q∈U,l≤(q₁ ⟨q,hq⟩).2.val}:=by
    intro l bl
    have h:=C.closedHigh i l (start.trans bl.le)
    have equal:{q:Q|∃hq:q∈U,l≤(q₁ ⟨q,hq⟩).2.val}=(C.room i:Set Q)∩(C.depth i) ⁻¹' Ici l:=by
      ext q
      constructor
      · rintro ⟨qu,lq⟩
        refine ⟨qu.1,?_⟩
        rw [(qa ⟨q,qu⟩).2] at lq
        change l≤C.depth i q
        rwa [depth]
      · rintro ⟨qr,lq⟩
        have ql:l≤C.depth i q:=lq
        have qu:q∈U:=⟨qr,bl.trans_le ql⟩
        refine ⟨qu,?_⟩
        rw [(qa ⟨q,qu⟩).2]
        rwa [depth] at ql
    rwa [equal]
  exact ⟨⟨U,b,q₁,close⟩,rfl,src,qa⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_original_closed_log_roster_itself_pays_the_topological_collar_before_its_final_regular_recut
