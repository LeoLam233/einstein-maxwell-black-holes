import integration_tod3.SpinActualTheActualCompactFaceMaxwellFieldsDetermineTheTangentZAndThresholdAndBothNormalTracesWithoutAnExtraGluingAssumption
import integration_tod3.RestActualOuterTailNoFirstReach

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic EMClassification.PairedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000

theorem actual_spin_the_two_original_order_seam_fluxes_are_uniformly_linear_using_only_the_original_side_derivatives_and_continuous_boundary_traces
    {Ω:Type*} [TopologicalSpace Ω] [CompactSpace Ω] (S:ℝ)
    (u w t e z du dt dz:Ω×ℝ→ℝ):
    let K:=(univ:Set Ω)×ˢ(Icc 0 S)
    (∀h∈({u,w,t,e,z,du,dt,dz}:Set (Ω×ℝ→ℝ)),ContinuousOn h K)→
    (∀q∈K,0≤u q ∧ 0≤w q)→(∀y,u (y,0)=w (y,0) ∧ t (y,0)=0 ∧ z (y,0)=0)→
    (∀y s,s∈Ioo 0 S→HasDerivAt (fun l=>u (y,l)-w (y,l)) (du (y,s)) s ∧
      HasDerivAt (fun l=>t (y,l)) (dt (y,s)) s ∧ HasDerivAt (fun l=>z (y,l)) (dz (y,s)) s)→
    ∃B:ℝ,0≤B ∧ ∀q∈K,|pairedNormalFlux (u q) (w q) (t q) (e q) (z q)|≤B*q.2 ∧
      |pairedNormalFlux (w q) (u q) (t q) (e q) (z q)|≤B*q.2:=by
  intro K reg non trace jets
  let V:=fun q=>1+|u q|+|w q|+|e q|+|du q|+|dt q|+|dz q|
  have S₁ (h:Ω×ℝ→ℝ) (hh:h∈({u,w,t,e,z,du,dt,dz}:Set (Ω×ℝ→ℝ))):ContinuousOn (fun q=>|h q|) K:=(reg h hh).abs
  have cu:=S₁ u (by simp)
  have cw:=S₁ w (by simp)
  have ce:=S₁ e (by simp)
  have cdu:=S₁ du (by simp)
  have cdt:=S₁ dt (by simp)
  have cdz:=S₁ dz (by simp)
  have Vc:ContinuousOn V K:=by
    exact (((((continuousOn_const.add cu).add cw).add ce).add cdu).add cdt).add cdz
  have kc:IsCompact K:=isCompact_univ.prod isCompact_Icc
  obtain ⟨a,large⟩:=(kc.image_of_continuousOn Vc).bddAbove
  let A:=max 1 a
  have one:(1:ℝ)≤A:=le_max_left _ _
  have bounds (q:Ω×ℝ) (qk:q∈K):u q+w q≤A ∧ |e q|≤A ∧ |du q|≤A ∧ |dt q|≤A ∧ |dz q|≤A:=by
    have h:V q≤A:=(large ⟨q,qk,rfl⟩).trans (le_max_right _ _)
    dsimp only [V] at h
    obtain ⟨p,p'⟩:=non q qk
    rw [abs_of_nonneg p,abs_of_nonneg p'] at h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h,p,p',abs_nonneg (e q),abs_nonneg (du q),abs_nonneg (dt q),abs_nonneg (dz q)]
  refine ⟨2*A^3+A^2,by have a:0≤A:=zero_le_one.trans one;positivity,?_⟩
  rintro ⟨y,s⟩ hs
  have single (h d:Ω×ℝ→ℝ) (hc:ContinuousOn h K) (f0:h (y,0)=0)
      (der:∀l∈Ioo 0 S,HasDerivAt (fun x=>h (y,x)) (d (y,l)) l)
      (bd:∀r∈Icc 0 S,|d (y,r)|≤A):|h (y,s)|≤A*s:=by
    have sn : 0≤s := hs.2.1
    rcases sn.eq_or_lt with eq|pos
    · have s0 : s=0 := eq.symm
      calc
        |h (y,s)|=0:=by rw [s0,f0,abs_zero]
        _≤A*s:=mul_nonneg (zero_le_one.trans one) sn
    · have cc:ContinuousOn (fun l=>h (y,l)) (Icc 0 s):=hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hl=>⟨mem_univ _,⟨hl.1,hl.2.trans hs.2.2⟩⟩)
      have hd (l:ℝ) (hl:l∈Ioo 0 s):∃v,HasDerivAt (fun x=>h (y,x)) v l ∧ |v|≤A:=
        ⟨d (y,l),der l ⟨hl.1,hl.2.trans_le hs.2.2⟩,bd l ⟨hl.1.le,hl.2.le.trans hs.2.2⟩⟩
      simpa only [f0,sub_zero] using rest_mass_actual_lipschitz_scalar_inside_interval (fun l=>h (y,l)) 0 s A pos cc hd
  have D:=single (fun q=>u q-w q) du ((reg u (by simp)).sub (reg w (by simp))) (sub_eq_zero.mpr (trace y).1)
    (fun l hl=>(jets y l hl).1) (fun l hl=>(bounds (y,l) ⟨mem_univ _,hl⟩).2.2.1)
  have T:=single t dt (reg t (by simp)) (trace y).2.1 (fun l hl=>(jets y l hl).2.1) (fun l hl=>(bounds (y,l) ⟨mem_univ _,hl⟩).2.2.2.1)
  have Z:=single z dz (reg z (by simp)) (trace y).2.2 (fun l hl=>(jets y l hl).2.2) (fun l hl=>(bounds (y,l) ⟨mem_univ _,hl⟩).2.2.2.2)
  exact actual_spin_the_actual_Maxwell_folded_flux_vanishes_linearly_at_the_seam_in_either_order_without_differentiating_the_switch _ _ _ _ _ _ A hs.2.1 one (non _ hs).1 (non _ hs).2 (bounds _ hs).1 D T (bounds _ hs).2.1 Z
#print axioms actual_spin_the_two_original_order_seam_fluxes_are_uniformly_linear_using_only_the_original_side_derivatives_and_continuous_boundary_traces
end
end EMClassification.Tod3.SpinEnd
