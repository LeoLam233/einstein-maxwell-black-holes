import C30RSeatEndsSmoothPhysicalZeroTimeReference
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
set_option maxHeartbeats 0

/-- The change from two positive ORIGINAL normal coefficients to the actual
balanced radius, group time and initial angle is an honest smooth open
diffeomorphism. No constant boost rate, fixed-angle period, assumed radial
diffeomorphism or stationary recut inverse enters this construction. A
nonconstant gauge w contributes opposite factors to the two real axes. -/
theorem the_genuine_smooth_moving_normal_clock_converts_the_positive_quadrant_into_one_whole_stationary_time_and_radius_chart_with_explicit_inverse_for_both_actual_axes
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (w:C→ℝ)(ws:ContMDiff 𝓘(ℝ,ℝ×ℝ) RModel ∞ w)
    (E:(ℝ×C)≃ₜ(ℝ×C))(τ:ℝ×C→ℝ)(P:ℝ→C→C)
    (es:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) (RModel.prod 𝓘(ℝ,ℝ×ℝ)) ∞ E)
    (ei:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) (RModel.prod 𝓘(ℝ,ℝ×ℝ)) ∞ E.symm)
    (back:∀l y,E.symm (l,y)=(τ (l,y),P (-τ (l,y)) y)):
    let I:=𝓘(ℝ,ℝ×ℝ);let J:=RModel.prod I;let A:=RModel.prod J;let V:=ℝ×ℝ×C
    let radius:=fun a b:ℝ=>Real.exp ((Real.log a+Real.log b)/2)
    let ll:=fun (a b:ℝ)(y:C)=>(Real.log a-Real.log b)/2-w y
    let lift:=fun z:V=>E (z.1,z.2.2)
    let l:=fun z:V=>(lift z).1+w (lift z).2
    ∃U:OpenPartialHomeomorph V V,
      U.source={z|0<z.2.1} ∧ U.target={z|0<z.1 ∧ 0<z.2.1} ∧
      (∀z:V,U z=(z.2.1*Real.exp (l z),z.2.1*Real.exp (-(l z)),(lift z).2)) ∧
      (∀a b y,U.symm (a,b,y)=(τ (ll a b y,y),radius a b,P (-τ (ll a b y,y)) y)) ∧
      ContMDiff A A ∞ U ∧ (∀z∈U.target,ContMDiffAt A A ∞ U.symm z) ∧
      ∀z∈U.source,(U z).1*(U z).2.1=z.2.1^2 ∧
        (Real.log (U z).1-Real.log (U z).2.1)/2=l z:=by
  classical
  intro I J A V radius ll lift l
  let r:=fun z:V=>z.2.1
  let F:=fun z:V=>(r z*Real.exp (l z),r z*Real.exp (-(l z)),(lift z).2)
  let foot:=fun z:V=>E.symm (ll z.1 z.2.1 z.2.2,z.2.2)
  let G:=fun z:V=>((foot z).1,radius z.1 z.2.1,(foot z).2)
  let U:Set V:={z|0<r z}
  let O:Set V:={z|0<z.1 ∧ 0<z.2.1}
  have ar:ContMDiff A RModel ∞ r:=contMDiff_fst.comp contMDiff_snd
  have ay:ContMDiff A I ∞ (fun z:V=>z.2.2):=contMDiff_snd.comp contMDiff_snd
  have aL:ContMDiff A J ∞ lift:=es.comp (contMDiff_fst.prodMk ay)
  have aℓ:ContMDiff A RModel ∞ l:=(contMDiff_fst.comp aL).add (ws.comp (contMDiff_snd.comp aL))
  have ue:ContMDiff RModel RModel ∞ Real.exp:=contMDiff_iff_contDiff.mpr Real.contDiff_exp
  have aF:ContMDiff A A ∞ F:=(ar.mul (ue.comp aℓ)).prodMk
    ((ar.mul (ue.comp aℓ.neg)).prodMk (contMDiff_snd.comp aL))
  have aG(z:V)(hz:z∈O):ContMDiffAt A A ∞ G z:=by
    have z1:0<z.1:=hz.1
    have z2:0<r z:=hz.2
    have loga:ContMDiffAt A RModel ∞ (fun x:V=>Real.log x.1) z:=
      (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr z1.ne')).comp z (contMDiff_fst z)
    have logb:ContMDiffAt A RModel ∞ (fun x:V=>Real.log x.2.1) z:=
      (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr z2.ne')).comp z (ar z)
    have half:ContMDiff RModel RModel ∞ (fun t:ℝ=>t/2):=contMDiff_iff_contDiff.mpr (contDiff_id.div_const 2)
    have rad:ContMDiffAt A RModel ∞ (fun x:V=>radius x.1 x.2.1) z:=
      (ue _).comp z ((half _).comp z (loga.add logb))
    have ag:ContMDiffAt A RModel ∞ (fun x:V=>ll x.1 x.2.1 x.2.2) z:=
      ((half _).comp z (loga.sub logb)).sub ((ws.comp ay) z)
    have af:ContMDiffAt A J ∞ foot z:=(ei _).comp z (ag.prodMk (ay z))
    exact ((contMDiff_fst _).comp z af).prodMk (rad.prodMk ((contMDiff_snd _).comp z af))
  have logs(r' t:ℝ)(p:0<r'):
      Real.log (r'*Real.exp t)=Real.log r'+t ∧ Real.log (r'*Real.exp (-t))=Real.log r'-t:=by
    rw [Real.log_mul p.ne' (Real.exp_pos t).ne',Real.log_mul p.ne' (Real.exp_pos (-t)).ne',Real.log_exp,Real.log_exp]
    exact ⟨rfl,by ring⟩
  have fields(z:V)(hz:z∈U):radius (F z).1 (F z).2.1=r z ∧ ll (F z).1 (F z).2.1 (F z).2.2=(lift z).1:=by
    obtain ⟨p,n⟩:=logs (r z) (l z) hz
    constructor
    · change Real.exp ((Real.log (r z*Real.exp (l z))+Real.log (r z*Real.exp (-(l z))))/2)=r z
      rw [p,n,show (Real.log (r z)+l z+(Real.log (r z)-l z))/2=Real.log (r z) by ring,Real.exp_log hz]
    · change (Real.log (r z*Real.exp (l z))-Real.log (r z*Real.exp (-(l z))))/2-w (lift z).2=_
      rw [p,n];dsimp only [l];ring
  have left(z:V)(hz:z∈U):G (F z)=z:=by
    obtain ⟨r0,l0⟩:=fields z hz
    have ft:foot (F z)=(z.1,z.2.2):=by change E.symm (_, (lift z).2)=_;rw [l0];exact E.symm_apply_apply _
    change ((foot (F z)).1,radius (F z).1 (F z).2.1,(foot (F z)).2)=_
    rw [ft,r0]
  have right(z:V)(hz:z∈O):F (G z)=z:=by
    have e:lift (G z)=(ll z.1 z.2.1 z.2.2,z.2.2):=by
      change E ((foot z).1,(foot z).2)=_;exact E.apply_symm_apply _
    have g:l (G z)=(Real.log z.1-Real.log z.2.1)/2:=by
      change (lift (G z)).1+w (lift (G z)).2=_;rw [e];dsimp only [ll];ring
    have p:r (G z)*Real.exp (l (G z))=z.1:=by
      change Real.exp ((Real.log z.1+Real.log z.2.1)/2)*Real.exp (l (G z))=_
      rw [g,←Real.exp_add,show (Real.log z.1+Real.log z.2.1)/2+(Real.log z.1-Real.log z.2.1)/2=Real.log z.1 by ring,Real.exp_log hz.1]
    have n:r (G z)*Real.exp (-(l (G z)))=z.2.1:=by
      change Real.exp ((Real.log z.1+Real.log z.2.1)/2)*Real.exp (-(l (G z)))=_
      rw [g,←Real.exp_add,show (Real.log z.1+Real.log z.2.1)/2+ -((Real.log z.1-Real.log z.2.1)/2)=Real.log z.2.1 by ring,Real.exp_log hz.2]
    have row:(lift (G z)).2=z.2.2:=by rw [e]
    apply Prod.ext p
    exact Prod.ext n row
  let T:OpenPartialHomeomorph V V:={
    toFun:=F
    invFun:=G
    source:=U
    target:=O
    map_source':=fun z h=>⟨mul_pos h (Real.exp_pos _),mul_pos h (Real.exp_pos _)⟩
    map_target':=fun z _=>Real.exp_pos _
    left_inv':=left
    right_inv':=right
    open_source:=isOpen_lt continuous_const ar.continuous
    open_target:=(isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const ar.continuous)
    continuousOn_toFun:=aF.continuous.continuousOn
    continuousOn_invFun:=fun z hz=>(aG z hz).continuousAt.continuousWithinAt }
  refine ⟨T,rfl,rfl,fun _=>rfl,?_,aF,aG,?_⟩
  · intro a b y
    change ((E.symm (ll a b y,y)).1,radius a b,(E.symm (ll a b y,y)).2)=_
    rw [back]
  · intro z hz
    obtain ⟨p,n⟩:=logs (r z) (l z) hz
    change (r z*Real.exp (l z))*(r z*Real.exp (-(l z)))=(r z)^2 ∧
      (Real.log (r z*Real.exp (l z))-Real.log (r z*Real.exp (-(l z))))/2=l z
    rw [p,n,Real.exp_neg];constructor
    · field_simp <;> ring
    · ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_smooth_moving_normal_clock_converts_the_positive_quadrant_into_one_whole_stationary_time_and_radius_chart_with_explicit_inverse_for_both_actual_axes
