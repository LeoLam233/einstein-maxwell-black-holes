import C30RSeatSpin.OriginalPhysicalEachOnePrescribedConvexAngularMarkKeepsItsExactSignedCrossingOnTheSameAttachedProductR2
import C30RSeatSpin.OriginalPhysicalTheSameChosenOriginalAngleRestrictsToItsOwnConvexFootWithBothUnchangedSmoothReaders

/-! The two selected rooms of the same actual face have the same first
normal slot; only their two original angular readers change. Thus
overlaps are smooth through the face itself, without an auxiliary
spacetime extension of either receiving writer. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology TopologicalSpace Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)

theorem c30rTod2_two_literal_crossing_charts_of_one_actual_signed_product_have_their_full_smooth_transition_through_the_original_face
    {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y][ChartedSpace Ω Y]
    (U:Set X)(J:U≃ₜY×Ioo (-(1/2:ℝ)) (1/2))
    (T:V≃L[ℝ](ℝ×Ω))(c:ℝ)
    (k l:OpenPartialHomeomorph X V)(θ φ:OpenPartialHomeomorph Y Ω)
    (sk:∀x,x∈k.source↔∃h:x∈U,(J ⟨x,h⟩).1∈θ.source)
    (sl:∀x,x∈l.source↔∃h:x∈U,(J ⟨x,h⟩).1∈φ.source)
    (rk:∀q:U,T (k q.val)=(c*(J q).2.val,θ (J q).1))
    (rl:∀q:U,T (l q.val)=(c*(J q).2.val,φ (J q).1))
    (kb:ContMDiffOn I₂ I₂ ∞ θ.symm θ.target)(lf:ContMDiffOn I₂ I₂ ∞ φ φ.source):
    ∀x,x∈k.source→x∈l.source→ContDiffAt ℝ ∞ (l∘k.symm) (k x):=by
  intro x xk xl
  obtain ⟨h,hθ⟩:=(sk x).mp xk
  obtain ⟨h',hφ⟩:=(sl x).mp xl
  let y:=(J ⟨x,h⟩).1
  let b:=θ y
  have yθ:y∈θ.source:=hθ
  have yφ:y∈φ.source:=hφ
  have bT:b∈θ.target:=θ.map_source yθ
  let m:Ω→Ω:=φ∘θ.symm
  let f:V→V:=l∘k.symm
  let g:V→V:=fun z=>T.symm ((T z).1,m (T z).2)
  let O:=k.target∩k.symm ⁻¹' l.source
  have Oo:IsOpen O:=k.continuousOn_symm.isOpen_inter_preimage k.open_target l.open_source
  have rows(z:V)(zO:z∈O):f z=g z:=by
    let q:=k.symm z
    have qk:q∈k.source:=k.map_target zO.1
    have ql:q∈l.source:=zO.2
    obtain ⟨qV,qt⟩:=(sk q).mp qk
    let p:U:=⟨q,qV⟩
    have ra:T z=(c*(J p).2.val,θ (J p).1):=by rw [←k.right_inv zO.1];exact rk p
    apply T.injective
    change T (l q)=T (T.symm ((T z).1,m (T z).2))
    rw [T.apply_symm_apply,rl p,ra]
    exact Prod.ext rfl (congrArg φ (θ.left_inv qt)).symm
  have mf:ContMDiffAt I₂ I₂ ∞ φ (θ.symm b):=by
    change ContMDiffAt I₂ I₂ ∞ φ (θ.symm (θ y))
    rw [θ.left_inv yθ]
    exact lf.contMDiffAt (φ.open_source.mem_nhds yφ)
  have mD:ContDiffAt ℝ ∞ m b:=
    contMDiffAt_iff_contDiffAt.mp (mf.comp b (kb.contMDiffAt (θ.open_target.mem_nhds bT)))
  have atB:(T (k x)).2=b:=congrArg Prod.snd (rk ⟨x,h⟩)
  have TL:ContDiffAt ℝ ∞ (T:V→ℝ×Ω) (k x):=T.contDiff.contDiffAt
  have f₁:ContDiffAt ℝ ∞ (fun z:V=>(T z).1) (k x):=
    (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:ℝ×Ω→ℝ)).contDiffAt.comp (k x) TL
  have f₂:ContDiffAt ℝ ∞ (fun z:V=>(T z).2) (k x):=
    (contDiff_snd:ContDiff ℝ ∞ (Prod.snd:ℝ×Ω→Ω)).contDiffAt.comp (k x) TL
  have dM:ContDiffAt ℝ ∞ m ((T (k x)).2):=by rw [atB];exact mD
  let P:V→ℝ×Ω:=fun z=>((T z).1,m (T z).2)
  have dA:ContDiffAt ℝ ∞ (m∘(fun z:V=>(T z).2)) (k x):=
    ContDiffAt.comp (g:=m) (f:=fun z:V=>(T z).2) (k x) dM f₂
  have dP:ContDiffAt ℝ ∞ P (k x):=f₁.prodMk dA
  have dI:ContDiffAt ℝ ∞ (T.symm:ℝ×Ω→V) (P (k x)):=T.symm.contDiff.contDiffAt
  have gg:ContDiffAt ℝ ∞ g (k x):=ContDiffAt.comp (g:=(T.symm:ℝ×Ω→V)) (f:=P) (k x) dI dP
  have ox:k x∈O:=⟨k.map_source xk,by change k.symm (k x)∈l.source;rwa [k.left_inv xk]⟩
  exact gg.congr_of_eventuallyEq (by filter_upwards [Oo.mem_nhds ox] with z zO;exact rows z zO)

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_two_literal_crossing_charts_of_one_actual_signed_product_have_their_full_smooth_transition_through_the_original_face
