import C30RTod5TheSameActualExtremeClockReadsTheWholeSignedSwitchSpacetimeThroughItsLiteralOriginalScaledCorotatingWriterR2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.SpinWeak Tod3.StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PI" => (ModelWithCorners.prod I₂ RModel)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

def c30rTod5OriginalFixedAlphaCoordinateChange
    (a:OpenPartialHomeomorph C Ω)(Φ:C×ℝ→C)(k:ℝ)(z:E):E :=
  let s:=c30rTod5CanonicalTravelSlots z
  c30rTod5CanonicalTravelSlots.symm (s.1,s.2.1,a (Φ (a.symm s.2.2,k*(s.2.1*s.1))))

def c30rTod5OriginalFixedAlphaCoordinateRoom
    (a:OpenPartialHomeomorph C Ω)(Φ:C×ℝ→C)(k:ℝ):Set E :=
  {z | let s:=c30rTod5CanonicalTravelSlots z
       s.2.2∈a.target ∧ Φ (a.symm s.2.2,k*(s.2.1*s.1))∈a.source}

private theorem c30rTod5_the_true_original_fixed_alpha_change_is_smooth_on_its_entire_actual_angular_domain
    (a:OpenPartialHomeomorph C Ω)(Φ:C×ℝ→C)(k:ℝ)
    (F:ContMDiff PI I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target):
    let U:=c30rTod5OriginalFixedAlphaCoordinateRoom a Φ k
    IsOpen U ∧ ContDiffOn ℝ ∞ (c30rTod5OriginalFixedAlphaCoordinateChange a Φ k) U:=by
  intro U
  let Q:=c30rTod5CanonicalTravelSlots
  let t:=fun z:E=>(Q z).1
  let r:=fun z:E=>(Q z).2.1
  let w:=fun z:E=>(Q z).2.2
  let j:=fun z:E=>k*(r z*t z)
  let D:=w ⁻¹' a.target
  have tS:ContDiff ℝ ∞ t:=contDiff_fst.comp Q.contDiff
  have rS:ContDiff ℝ ∞ r:=(contDiff_fst.comp contDiff_snd).comp Q.contDiff
  have wS:ContDiff ℝ ∞ w:=(contDiff_snd.comp contDiff_snd).comp Q.contDiff
  have kc:ContDiff ℝ ∞ (fun _:E=>k):=contDiff_const
  have jS:ContDiff ℝ ∞ j:=kc.mul (rS.mul tS)
  have Do:IsOpen D:=a.open_target.preimage wS.continuous
  have wM:ContMDiff NativeSpaceTimeModel I₂ ∞ w:=contMDiff_iff_contDiff.mpr wS
  have jM:ContMDiff NativeSpaceTimeModel RModel ∞ j:=contMDiff_iff_contDiff.mpr jS
  have m:ContMDiffOn NativeSpaceTimeModel I₂ ∞ (a.symm∘w) D:=
    bs.comp wM.contMDiffOn (fun _ hw=>hw)
  let ψ:=fun z:E=>Φ (a.symm (w z),j z)
  have allF:ContMDiffOn PI I₂ ∞ Φ (univ:Set (C×ℝ)):=F.contMDiffOn
  have ψs:ContMDiffOn NativeSpaceTimeModel I₂ ∞ ψ D:=
    allF.comp (m.prodMk jM.contMDiffOn) (fun _ _=>mem_univ _)
  have Uo:IsOpen U:=ψs.continuousOn.isOpen_inter_preimage Do a.open_source
  have out:ContMDiffOn NativeSpaceTimeModel I₂ ∞ (a∘ψ) U:=
    as.comp (ψs.mono (fun _ hu=>hu.1)) (fun _ hu=>hu.2)
  have C:ContDiffOn ℝ ∞ (a∘ψ) U:=contMDiffOn_iff_contDiffOn.mp out
  exact ⟨Uo,Q.symm.contDiff.comp_contDiffOn (tS.contDiffOn.prodMk (rS.contDiffOn.prodMk C))⟩

/-- The fixed-alpha physical zoom changes only the actual angular
label by its own solenoidal flow. It has its own smooth inverse at
every real positive receiving angle, and both the physical clock row
and the real radius row stay literally the same. -/
theorem c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
    (a:OpenPartialHomeomorph C Ω)(Φ:C×ℝ→C)(k:ℝ)
    (F:ContMDiff PI I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (z0:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t)):
    let f:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ k
    let g:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-k)
    let U:=c30rTod5OriginalFixedAlphaCoordinateRoom a Φ k
    let V:=c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-k)
    IsOpen U ∧ IsOpen V ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g V ∧
    (∀z∈U,f z∈V ∧ g (f z)=z) ∧
    (∀z:E,axisRead 0 (f z)=axisRead 0 z ∧ axisRead 1 (f z)=axisRead 1 z) ∧
    ∀z∈U,Function.Injective (fderiv ℝ f z) ∧ Function.Surjective (fderiv ℝ f z):=by
  intro f g U V
  obtain ⟨Uo,ft⟩:=c30rTod5_the_true_original_fixed_alpha_change_is_smooth_on_its_entire_actual_angular_domain a Φ k F as bs
  obtain ⟨Vo,gt⟩:=c30rTod5_the_true_original_fixed_alpha_change_is_smooth_on_its_entire_actual_angular_domain a Φ (-k) F as bs
  let Q:=c30rTod5CanonicalTravelSlots
  have fx(z:E):Q (f z)=((Q z).1,(Q z).2.1,a (Φ (a.symm (Q z).2.2,k*((Q z).2.1*(Q z).1)))):=
    Q.apply_symm_apply _
  have gx(z:E):Q (g z)=((Q z).1,(Q z).2.1,a (Φ (a.symm (Q z).2.2,(-k)*((Q z).2.1*(Q z).1)))):=
    Q.apply_symm_apply _
  have inv(z:E)(h:z∈U):f z∈V ∧ g (f z)=z:=by
    let b:=Φ (a.symm (Q z).2.2,k*((Q z).2.1*(Q z).1))
    have hh:b∈a.source:=h.2
    have bx:a.symm (a b)=b:=a.left_inv hh
    have ret:Φ (b,(-k)*((Q z).2.1*(Q z).1))=a.symm (Q z).2.2:=by
      dsimp only [b]
      rw [←add,show k*((Q z).2.1*(Q z).1)+(-k)*((Q z).2.1*(Q z).1)=0 by ring,z0]
    have ff:f z∈V:=by
      change (Q (f z)).2.2∈a.target ∧ Φ (a.symm (Q (f z)).2.2,(-k)*((Q (f z)).2.1*(Q (f z)).1))∈a.source
      rw [fx]
      change a b∈a.target ∧ Φ (a.symm (a b),(-k)*((Q z).2.1*(Q z).1))∈a.source
      exact ⟨a.map_source hh,by rw [bx,ret];exact a.map_target h.1⟩
    refine ⟨ff,Q.injective ?_⟩
    rw [gx,fx]
    change ((Q z).1,(Q z).2.1,a (Φ (a.symm (a b),(-k)*((Q z).2.1*(Q z).1))))=Q z
    have atT:(Q z).2.2∈a.target:=h.1
    have law:a (a.symm (Q z).2.2)=(Q z).2.2:=a.right_inv atT
    rw [bx,ret,law]
  refine ⟨Uo,Vo,ft,gt,inv,fun z=>⟨congrArg Prod.fst (fx z),congrArg (fun q:ℝ×ℝ×Ω=>q.2.1) (fx z)⟩,?_⟩
  intro z hz
  have dF:DifferentiableAt ℝ f z:=(ft.contDiffAt (Uo.mem_nhds hz)).differentiableAt (by simp)
  have dG:DifferentiableAt ℝ g (f z):=(gt.contDiffAt (Vo.mem_nhds (inv z hz).1)).differentiableAt (by simp)
  have dI:HasFDerivAt (g∘f) (ContinuousLinearMap.id ℝ E) z:=
    (hasFDerivAt_id z).congr_of_eventuallyEq ((Uo.eventually_mem hz).mono (fun x X=>(inv x X).2))
  have eq: (fderiv ℝ g (f z)).comp (fderiv ℝ f z)=ContinuousLinearMap.id ℝ E:=
    (dG.hasFDerivAt.comp z dF.hasFDerivAt).unique dI
  have inj:Function.Injective (fderiv ℝ f z):=by
    intro x y e
    have same(w:E):fderiv ℝ g (f z) (fderiv ℝ f z w)=w:=congrArg (fun A:E→L[ℝ]E=>A w) eq
    exact (same x).symm.trans ((congrArg (fderiv ℝ g (f z)) e).trans (same y))
  exact ⟨inj,(LinearMap.injective_iff_surjective (f:=(fderiv ℝ f z).toLinearMap)).mp inj⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
