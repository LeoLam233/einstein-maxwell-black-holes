import C30RTod5TheActualMovingExtremeVerticalAndItsContactOrientationGiveOneWholePhysicalFixedAlphaRecutOfTheSameOldOrFinalGraphR5
import C30RTod5EachExactChosenInnerCapHasItsPhysicalOldTrajectoryAndAUniformActiveBandOnItsOwnFiniteReceivingRoomsR3

namespace EMClassification.Tod4
open Set Function Filter
open Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PC" => (RModel.prod I₂)
variable {M S:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
local notation "Q" => (C30RBase H)

theorem c30rTod5_the_actual_old_corotating_trajectory_keeps_its_true_zero_time_square_at_every_real_time
    (N:RestActualOriginalPhysicalEndReceipt H τ)(q:C→Q)(P:ℝ→C→C)
    (Padd:∀s t y,P (s+t) y=P s (P t y))(t:ℝ)(y:C):
    let X:=fun z:C=>fun s:ℝ=>(N.product (s,q (P (-s) z))).val
    (∀z s,MDifferentiableAt RModel STModel (X z) s) →
    H.g (X y t) (velocity (X y) t) (velocity (X y) t)=
      H.g (X (P (-t) y) 0) (velocity (X (P (-t) y)) 0) (velocity (X (P (-t) y)) 0) :=by
  intro X diff
  let b:=P (-t) y
  let A:=fun s:ℝ=>t+s
  let F:=fun p:M=>H.flow.eval t p
  have eq:X y∘A=F∘X b:=by
    funext s
    change (N.product (t+s,q (P (-(t+s)) y))).val=
      H.flow.eval t (N.product (s,q (P (-s) (P (-t) y)))).val
    rw [←Padd,show -s+ -t= -(t+s) by ring,N.flow (t+s),N.flow s,←H.flow.add]
  have at0:A 0=t:=by simp [A]
  have z₀:X y t=F (X b 0):=by
    simpa only [Function.comp_apply,at0] using congrFun eq 0
  have aD:HasDerivAt A 1 0:=by
    simpa only [A,id_eq] using (hasDerivAt_id (0:ℝ)).const_add t
  have aV:mfderiv RModel RModel A 0 (1:ℝ)=1:=by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ A (0:ℝ) (1:ℝ)=1
    rw [aD.hasFDerivAt.fderiv]
    change (1:ℝ)*1=1
    norm_num
  have cD:MDifferentiableAt STModel STModel F (X b 0):=
    (H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have vel:velocity (X y) t=mfderiv STModel STModel F (X b 0) (velocity (X b) 0):=by
    change mfderiv RModel STModel (X y) t (1:ℝ)=_
    calc
      _=mfderiv RModel STModel (X y∘A) 0 (1:ℝ):=by
        rw [mfderiv_comp 0 (diff y (A 0)) aD.differentiableAt.mdifferentiableAt]
        change mfderiv RModel STModel (X y) t (1:ℝ)=
          mfderiv RModel STModel (X y) (A 0) (mfderiv RModel RModel A 0 (1:ℝ))
        rw [aV,at0]
      _=_:=by rw [eq,mfderiv_comp 0 cD (diff b 0)];rfl
  rw [z₀,vel]
  exact ((H.metric_stationary t).2 (X b 0) (velocity (X b) 0) (velocity (X b) 0)).symm

set_option maxHeartbeats 0 in
/-- At a positive finite rim the depth-preserving vertical curves
supplied by the already selected old physical cap are timelike
at every time on their own original stationary orbits. The
same whole smooth old section therefore has one corotating
height, without a second graph, a new angular family, or a
sign assumption on the stationary Killing generator. -/
theorem c30rTod5_the_same_selected_positive_old_cap_supplies_the_real_corotating_height_of_its_actual_spacelike_section
    [CompactSpace C][PreconnectedSpace C][Nonempty C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (a l κ:ℝ)(kp:0<κ)(target:e.target=Ioi a×ˢ(univ:Set C))
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)(phase:C30RTod5ActualCommonCapAngularPhase X)
    (travel:C30RTod5ActualOldInnerPhysicalTravel N e l κ X phase):
    letI:=H.actualOrbitChartedSpace
    ContMDiffOn PC CutModel ∞ e.symm e.target →
    ∃b:ℝ,a<b ∧ l<b ∧
      ∀(u:Q→ℝ)(B:ℝ),0≤B →
      let V:Set (ℝ×C):=Ioi b×ˢuniv
      let f:=u∘e.symm
      let S:=fun q:Q=>(N.product (u q,q)).val
      let P:=fun t:ℝ=>phase.action.eval (phase.ang*t)
      let v:=fun (d:ℝ)(y:C)(t:ℝ)=>(N.product (t,e.symm (d,P (-t) y))).val
      ContMDiff CutModel RModel ∞ u →
      (∀z∈V,|f z|≤B) →
      (∀z∈V,∀w:TangentSpace CutModel (e.symm z),
        let q:=e.symm z
        let z':=mfderiv CutModel STModel S q w
        0≤H.g (S q) z' z') →
      ∃h:ℝ×C→ℝ,ContMDiffOn PC RModel ∞ h V ∧
        (∀z∈V,|h z|≤B) ∧
        (∀z∈V,∀t,H.g (v z.1 z.2 t) (velocity (v z.1 z.2) t) (velocity (v z.1 z.2) t)<0) ∧
        let A:=fun z:ℝ×C=>(z.1,P (f z) z.2)
        let R:=fun z:ℝ×C=>(z.1,P (-h z) z.2)
        EqOn (h∘A) f V ∧ EqOn (f∘R) h V ∧ ∀z∈V,v z.1 z.2 (h z)=S (e.symm (R z)) :=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro es
  obtain ⟨δ,δp,t₀⟩:=travel
  let b:=max (max a l) (max (-Real.log δ) 0)+1
  have ab:a<b:=((le_max_left a l).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have lb:l<b:=((le_max_right a l).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have bp:0≤b:=(le_max_right (-Real.log δ) (0:ℝ)).trans ((le_max_right _ _).trans ((lt_add_one _).le))
  have ep(d:ℝ)(db:b<d):Real.exp (-d)<δ:=by
    have z:-Real.log δ<d:=((le_max_left (-Real.log δ) 0).trans (le_max_right _ _)).trans_lt
      ((lt_add_one _).trans db)
    have h:=Real.exp_lt_exp.mpr (neg_lt_neg z)
    rwa [neg_neg,Real.exp_log δp] at h
  refine ⟨b,ab,lb,?_⟩
  intro u B B₀ V f S P v us sz space
  have P₀(y:C):P 0 y=y:=by simp [P,phase.action.zero]
  have Pa(s t:ℝ)(y:C):P (s+t) y=P s (P t y):=by simp only [P,mul_add,phase.action.add]
  have Ps:ContMDiff PC I₂ ∞ (fun z:ℝ×C=>P z.1 z.2):=
    phase.smooth.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  have ve:V⊆e.target:=by
    intro z hz
    rw [target]
    exact ⟨ab.trans hz.1,mem_univ z.2⟩
  have fs:ContMDiffOn PC RModel ∞ f V:=us.comp_contMDiffOn (es.mono ve)
  have gs:ContMDiff CutModel STModel ∞ S:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp
      (N.productSmooth.comp (us.prodMk contMDiff_id))
  let q (d:ℝ)(y:C)(t:ℝ):Q:=e.symm (d,P (-t) y)
  have qs(d:ℝ)(db:b<d)(y:C):ContMDiff RModel CutModel ∞ (q d y):=by
    have z:ContMDiff RModel PC ∞ (fun t:ℝ=>(d,P (-t) y)):=
      contMDiff_const.prodMk (Ps.comp (contMDiff_id.neg.prodMk contMDiff_const))
    exact contMDiffOn_univ.mp (es.comp z.contMDiffOn (fun t _=>ve ⟨db,mem_univ _⟩))
  have vs(d:ℝ)(db:b<d)(y:C):ContMDiff RModel STModel ∞ (v d y):=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp
      (N.productSmooth.comp (contMDiff_id.prodMk (qs d db y)))
  have causal(d:ℝ)(db:b<d)(y:C)(t:ℝ):
      H.g (v d y t) (velocity (v d y) t) (velocity (v d y) t)<0:=by
    have same:=c30rTod5_the_actual_old_corotating_trajectory_keeps_its_true_zero_time_square_at_every_real_time
      N (fun y:C=>e.symm (d,y)) P Pa t y (fun y t=>(vs d db y).mdifferentiableAt (by simp))
    change H.g (v d y t) (velocity (v d y) t) (velocity (v d y) t)=
      H.g (v d (P (-t) y) 0) (velocity (v d (P (-t) y)) 0) (velocity (v d (P (-t) y)) 0) at same
    rw [same]
    have raw := t₀ d (lb.trans db) (ep d db) (P (-t) y)
    dsimp only at raw
    rw [if_neg kp.ne'] at raw
    let A:=fun s:ℝ=>(N.product (s,e.symm (d,phase.action.eval (-phase.ang*s) (P (-t) y)))).val
    change H.g (A 0) (velocity A 0) (velocity A 0)<0 at raw
    have hA:A=v d (P (-t) y):=by
      funext s
      dsimp only [A,v,P]
      rw [show -phase.ang*s=phase.ang*(-s) by ring]
    rw [hA] at raw
    exact raw
  let Φ:=fun p:C×ℝ=>p.1
  have Φs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ:=contMDiff_fst
  have Φ₀(y:C):Φ (y,0)=y:=rfl
  have Φa(y:C)(s t:ℝ):Φ (y,s+t)=Φ (Φ (y,s),t):=rfl
  have small(z:ℝ×C)(Z:z∈V):|Real.exp (-z.1)*f z|≤B:=by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (bp.trans Z.1.le)))).trans (sz z Z)
  have trans(d:ℝ)(db:b<d)(y:C):
      let r:=Real.exp (-d)
      let A₀:=Φ (P (f (d,y)) y,r*f (d,y))
      let c:=fun t:ℝ=>P (-t) (Φ (A₀,-(r*t)))
      deriv (fun t=>f (d,c t)) (f (d,y))≠1:=by
    intro r A₀ c
    let t:=f (d,y)
    let α:=P t y
    have eq:(fun s:ℝ=>f (d,c s))=(fun s:ℝ=>u (q d α s)):=rfl
    rw [eq]
    have contact:u (q d α t)=t:=by
      change u (e.symm (d,P (-t) (P t y)))=t
      rw [←Pa,neg_add_cancel,P₀]
      rfl
    have Qs:=qs d db α
    have Qd:MDifferentiableAt RModel CutModel (q d α) t:=Qs.mdifferentiableAt (by simp)
    have dh:DifferentiableAt ℝ (fun s:ℝ=>u (q d α s)) t:=
      (contMDiff_iff_contDiff.mp (us.comp Qs)).differentiable (by simp) t
    have ng:=causal d db α t
    let w:TangentSpace CutModel (q d α t):=mfderiv RModel CutModel (q d α) t (1:ℝ)
    have dv:velocity (S∘q d α) t=mfderiv CutModel STModel S (q d α t) w:=by
      change mfderiv RModel STModel (S∘q d α) t (1:ℝ)=_
      rw [mfderiv_comp t (gs.mdifferentiableAt (by simp)) Qd] <;> rfl
    have non:0≤H.g (S (q d α t)) (velocity (S∘q d α) t) (velocity (S∘q d α) t):=by
      rw [dv]
      exact space (d,P (-t) α) ⟨db,mem_univ _⟩ w
    have tneg:H.g (v d α t) (velocity (v d α) t) (velocity (v d α) t)<0:=ng
    apply c30rTod5_the_actual_timelike_test_curve_cannot_have_unit_graph_height_slope_on_its_original_spacelike_section
      N H.g (q d α) u 1 t _ contact dh.hasDerivAt Qd
    · let C₀:=fun s:ℝ=>(N.product ((1:ℝ)*s,q d α s)).val
      change H.g (C₀ t) (velocity C₀ t) (velocity C₀ t)<0
      have Cq:C₀=v d α:=funext (fun s=>by simp only [C₀,one_mul,v,q])
      rw [Cq]
      exact tneg
    · let C₁:=fun s:ℝ=>(N.product ((1:ℝ)*u (q d α s),q d α s)).val
      change 0≤H.g (C₁ t) (velocity C₁ t) (velocity C₁ t)
      have Cq:C₁=S∘q d α:=funext (fun s=>by simp only [C₁,one_mul,S,Function.comp_apply])
      rw [Cq]
      exact non
  obtain ⟨h,hs,_,forward,back⟩:=
    c30rTod5_the_actual_timelike_fixed_alpha_lines_and_the_same_spacelike_stationary_graph_make_its_own_normalized_smooth_recut
      b f P Φ Ps Φs P₀ Pa Φ₀ Φa B B₀ fs small trans
  let A:=fun z:ℝ×C=>(z.1,P (f z) z.2)
  let R:=fun z:ℝ×C=>(z.1,P (-h z) z.2)
  have fb:EqOn (f∘R) h V:=back
  refine ⟨h,hs,?_,fun z Z=>causal z.1 Z.1 z.2,forward,fb,?_⟩
  · intro z Z
    rw [←fb Z]
    exact sz (R z) ⟨Z.1,mem_univ _⟩
  · intro z Z
    change (N.product (h z,e.symm (R z))).val=(N.product (u (e.symm (R z)),e.symm (R z))).val
    have eq:u (e.symm (R z))=h z:=fb Z
    rw [eq]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_corotating_trajectory_keeps_its_true_zero_time_square_at_every_real_time
#print axioms EMClassification.Tod4.c30rTod5_the_same_selected_positive_old_cap_supplies_the_real_corotating_height_of_its_actual_spacelike_section
