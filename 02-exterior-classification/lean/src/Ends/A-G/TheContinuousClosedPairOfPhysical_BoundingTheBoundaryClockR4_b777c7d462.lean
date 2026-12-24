import C30RSeatEndsOneTrueCornerGraphWithPositiveTransverseSlopeHasAUniformClosedRadialProductRoomThroughBothOriginalHorizonFaces
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Set Filter Function Metric Topology
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option maxHeartbeats 0

/-- Move an actual positive-root graph to the gauge of a chosen observer.
The radius of the incoming chart is s=r²a(y)b(y); the open clock is
log(u/(r a(y)))-w(y).  Only the evaluated physical event is continued
to r=0.  Neither a,b nor their product is declared constant. -/
theorem joint_physical_normal_readings_on_a_closed_corner_rectangle_transfer_to_the_same_balanced_observer_radius_and_give_a_continuous_clock_only_on_the_positive_half
    {C Y M:Type*}[TopologicalSpace C][TopologicalSpace Y][TopologicalSpace M]
    (c:C)(p:M)(S:Set M)(θ:C→Y)(a b w:C→ℝ)(F:ℝ→ℝ→Y→M)(J:ℝ→ℝ→C→M)
    (δ:ℝ)(dp:0<δ)(V:Set Y)(vo:IsOpen V)(v0:θ c∈V)
    (u v:↥(Ico (0:ℝ) δ)×↥V→ℝ)(cu:Continuous u)(cv:Continuous v)
    (physical:Continuous (fun z=>F (u z) (v z) z.2.val))
    (data:∀z,u z*v z=z.1.val ∧ (0<z.1.val→0<u z ∧ 0<v z ∧ F (u z) (v z) z.2.val∈S))
    (centre:∀z,z.1.val=0→z.2.val=θ c→F (u z) (v z) z.2.val=p)
    (near:∀ᶠ x in 𝓝 c,ContinuousAt θ x ∧ ContinuousAt a x ∧ ContinuousAt b x ∧ ContinuousAt w x ∧ 0<a x ∧ 0<b x ∧
       ∀r l:ℝ,J r l x=F ((r*Real.exp (l+w x))*a x) ((r*Real.exp (-(l+w x)))*b x) (θ x)):
    ∃ε>0,∃W:Set C,IsOpen W ∧ c∈W ∧ ∃(H:ℝ×C→ℝ)(G:ℝ×C→M),
      ContinuousOn H (Ioo 0 ε ×ˢ W) ∧ ContinuousOn G (Ico 0 ε ×ˢ W) ∧
      (∀z∈Ioo 0 ε ×ˢ W,J z.1 (H z) z.2∈S ∧ G z=J z.1 (H z) z.2) ∧ G (0,c)=p:=by
  classical
  let M₀:=a c*b c+1
  have ac:=near.self_of_nhds
  have mp:0<M₀:=by dsimp [M₀];linarith [mul_pos ac.2.2.2.2.1 ac.2.2.2.2.2.1]
  have maxAt:a c*b c<M₀:=by dsimp [M₀];linarith
  have ub:∀ᶠ x in 𝓝 c,a x*b x<M₀:=(ac.2.1.mul ac.2.2.1).eventually (Iio_mem_nhds maxAt)
  have target:∀ᶠ x in 𝓝 c,θ x∈V:=ac.1.eventually (vo.mem_nhds v0)
  obtain ⟨W,part,wo,cw⟩:=_root_.mem_nhds_iff.mp (near.and (ub.and target))
  let ε:=min 1 (δ/M₀)
  have ep:0<ε:=lt_min zero_lt_one (div_pos dp mp)
  let D:=Ico (0:ℝ) ε ×ˢ W
  let O:=Ioo (0:ℝ) ε ×ˢ W
  have od:O⊆D:=fun z hz=>⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩
  let s:=fun z:ℝ×C=>z.1^2*(a z.2*b z.2)
  have spos(z:ℝ×C)(hz:z∈O):0<s z:=mul_pos (sq_pos_of_pos hz.1.1) (mul_pos (part hz.2).1.2.2.2.2.1 (part hz.2).1.2.2.2.2.2.1)
  have dst(z:ℝ×C)(hz:z∈D):s z∈Ico 0 δ:=by
    have w:0<a z.2*b z.2:=mul_pos (part hz.2).1.2.2.2.2.1 (part hz.2).1.2.2.2.2.2.1
    have r0:=hz.1.1
    have r1:z.1≤1:=(hz.1.2.trans_le (min_le_left _ _)).le
    have ma:z.1*M₀<δ:=(lt_div_iff₀ mp).mp (hz.1.2.trans_le (min_le_right _ _))
    have rr:z.1^2≤z.1:=by nlinarith [mul_nonneg r0 (sub_nonneg.mpr r1)]
    exact ⟨mul_nonneg (sq_nonneg _) w.le,(mul_le_mul_of_nonneg_right rr w.le).trans_lt
      ((mul_le_mul_of_nonneg_left (part hz.2).2.1.le r0).trans_lt ma)⟩
  let Z:=↥(Ico (0:ℝ) δ)×↥V
  let U : ↥D → Z := fun z => (⟨s z.val,dst z.val z.property⟩,⟨θ z.val.2,(part z.property.2).2.2⟩)
  have same(z:↥D):((U z).1.val,(U z).2.val)=(s z.val,θ z.val.2):=rfl
  have tC:Continuous U:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    have x:ContinuousAt (fun z:↥D=>z.val.2) z:=(continuous_snd.comp continuous_subtype_val).continuousAt
    have r:ContinuousAt (fun z:↥D=>z.val.1) z:=(continuous_fst.comp continuous_subtype_val).continuousAt
    have a':ContinuousAt (fun z:↥D=>a z.val.2) z:=ContinuousAt.comp (f:=fun z:↥D=>z.val.2) (g:=a) ((part z.property.2).1.2.1) x
    have b':ContinuousAt (fun z:↥D=>b z.val.2) z:=ContinuousAt.comp (f:=fun z:↥D=>z.val.2) (g:=b) ((part z.property.2).1.2.2.1) x
    have cr : ContinuousAt (fun y:↥D=>s y.val) z := (r.pow 2).mul (a'.mul b')
    have ct : ContinuousAt (fun y:↥D=>θ y.val.2) z := ContinuousAt.comp (f:=fun y:↥D=>y.val.2) (g:=θ) (part z.property.2).1.1 x
    have h₁ : ContinuousAt (fun y:↥D => (U y).1) z := tendsto_subtype_rng.mpr cr
    have h₂ : ContinuousAt (fun y:↥D => (U y).2) z := tendsto_subtype_rng.mpr ct
    exact h₁.prodMk h₂
  let G₀:=fun z:↥D=>F (u (U z)) (v (U z)) (θ z.val.2)
  let G:=fun z:ℝ×C=>if hz:z∈D then G₀ ⟨z,hz⟩ else p
  have gd(z:↥D):G z.val=G₀ z:=dif_pos z.property
  have gc:ContinuousOn G D:=continuousOn_iff_continuous_restrict.mpr ((physical.comp tC).congr (fun z=>(gd z).symm))
  let L:=fun z:↥O=>(⟨z.val,od z.property⟩:↥D)
  have lc:Continuous L:=continuous_subtype_val.subtype_mk _
  let f:=fun z:↥O=>Real.log (u (U (L z))/(z.val.1*a z.val.2))-w z.val.2
  let H:=fun z:ℝ×C=>if hz:z∈O then f ⟨z,hz⟩ else 0
  have clock(z:↥O):H z.val=f z:=dif_pos z.property
  have reg(z:↥O):0<u (U (L z)) ∧ 0<v (U (L z)) ∧ F (u (U (L z))) (v (U (L z))) (θ z.val.2)∈S:=
    (data (U (L z))).2 (spos z.val z.property)
  have hc:ContinuousOn H O:=by
    apply continuousOn_iff_continuous_restrict.mpr
    apply Continuous.congr _ (fun z=>(clock z).symm)
    apply continuous_iff_continuousAt.mpr
    intro z
    have pc:ContinuousAt (fun z:↥O=>z.val.2) z:=(continuous_snd.comp continuous_subtype_val).continuousAt
    have rc:ContinuousAt (fun z:↥O=>z.val.1) z:=(continuous_fst.comp continuous_subtype_val).continuousAt
    have av:ContinuousAt (fun z:↥O=>a z.val.2) z:=ContinuousAt.comp (f:=fun z:↥O=>z.val.2) (g:=a) ((part z.property.2).1.2.1) pc
    have wv:ContinuousAt (fun z:↥O=>w z.val.2) z:=ContinuousAt.comp (f:=fun z:↥O=>z.val.2) (g:=w) ((part z.property.2).1.2.2.2.1) pc
    have denom:=mul_pos z.property.1.1 (part z.property.2).1.2.2.2.2.1
    have tv:ContinuousAt (fun z:↥O=>u (U (L z))/(z.val.1*a z.val.2)) z:=((cu.comp (tC.comp lc)).continuousAt).div (rc.mul av) denom.ne'
    exact (ContinuousAt.comp (f:=fun z:↥O=>u (U (L z))/(z.val.1*a z.val.2)) (g:=Real.log) (Real.continuousAt_log (div_pos (reg z).1 denom).ne') tv).sub wv
  refine ⟨ε,ep,W,wo,cw,H,G,hc,gc,?_,?_⟩
  · intro z hz
    let x:↥O:=⟨z,hz⟩
    let q:=U (L x)
    let g:=u q/(z.1*a z.2)
    have ap:= (part hz.2).1.2.2.2.2.1
    have bp:= (part hz.2).1.2.2.2.2.2.1
    have gp:0<g:=div_pos (reg x).1 (mul_pos hz.1.1 ap)
    have fEq:H z+w z.2=Real.log g:=by rw [clock x];dsimp only [f,g,q,x];ring
    have e1:Real.exp (H z+w z.2)=g:=by rw [fEq,Real.exp_log gp]
    have e2:Real.exp (-(H z+w z.2))=g⁻¹:=by rw [Real.exp_neg,e1]
    have eq1:(z.1*Real.exp (H z+w z.2))*a z.2=u q:=by rw [e1];dsimp only [g];field_simp [hz.1.1.ne',ap.ne']
    have prod:u q*v q=z.1^2*(a z.2*b z.2):=(data q).1
    have eq2:(z.1*Real.exp (-(H z+w z.2)))*b z.2=v q:=by
      rw [e2];dsimp only [g];rw [inv_div]
      have uq : u q ≠ 0 := (reg x).1.ne'
      field_simp [uq]
      linear_combination prod.symm
    have jread:= (part hz.2).1.2.2.2.2.2.2 z.1 (H z)
    rw [eq1,eq2] at jread
    exact ⟨jread.symm ▸ (reg x).2.2,(gd (L x)).trans jread.symm⟩
  · have inside:((0:ℝ),c)∈D:=⟨⟨le_rfl,ep⟩,cw⟩
    let x:↥D:=⟨(0,c),inside⟩
    exact (gd x).trans (centre (U x) (by simp [s,U,x]) rfl)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.joint_physical_normal_readings_on_a_closed_corner_rectangle_transfer_to_the_same_balanced_observer_radius_and_give_a_continuous_clock_only_on_the_positive_half
