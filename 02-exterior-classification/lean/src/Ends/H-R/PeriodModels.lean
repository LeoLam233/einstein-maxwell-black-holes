import C30RSeatEndsAffinePeriodDomain
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Full-scale physical models along an ordinary returned ray, including a
possibly omitted affine origin. When the gain is unity, ALL affine time is
attained. With nonunit gain, every positive fixed-origin distance is attained
and every real logarithmic time has an actual physical event on the ray.
No smooth completion at the missing zero or neighboring-angle compatibility
is assumed or concluded from the one-dimensional return. -/
theorem a_genuine_advancing_return_on_an_original_maximal_affine_ray_produces_its_entire_translation_or_dilation_model_and_onto_physical_period_clock
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(b:ℝ×ℝ)
    (speed:0<b.2)(drift:0<b.1)(bij:BijOn (readLift b) (H.originalCenteredAffineDomain z) (H.originalCenteredAffineDomain z))
    (T:ℝ)(tp:0<T):
    let I:=H.originalCenteredAffineDomain z;let f:=readLift b;let m:=b.2⁻¹
    (m=1→I=univ ∧ SurjOn (fun r:ℝ=>T*r/b.1) I univ ∧ ∀r:ℝ,T*(f r)/b.1=T*r/b.1+T) ∧
     (m≠1→let o:=b.1/(1-m);let κ:=Real.log m/T;let A:=fun r:ℝ=>if 1<m then r-o else o-r
       let C:=A ⁻¹' Ioi 0;let clock:=fun r:ℝ=>Real.log (A r)/κ
       f o=o ∧ κ≠0 ∧ Real.exp (κ*T)=m ∧ C⊆I ∧ SurjOn A C (Ioi 0) ∧ SurjOn clock C univ ∧
        (∀r:ℝ,A (f r)=m*A r) ∧ ∀r∈C,f r∈C ∧ clock (f r)=clock r+T):=by
  intro I f m
  have form(r:ℝ):f r=m*r+b.1:=by change r/b.2+b.1=_;rw [div_eq_inv_mul]
  have zero:(0:ℝ)∈I:=(true_zero_read H z).1
  have cv:∀x∈I,∀y∈I,∀r:ℝ,x≤r→ r≤y→ r∈I:=by
    intro x xi y yi r xr ry
    exact (H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z).2.1 x xi y yi ⟨xr,ry⟩
  obtain ⟨full,line,_,_⟩:=invariant_actual_affine_interval_contains_the_entire_advancing_component_including_the_whole_line_in_the_translation_case I cv zero b speed drift bij
  have mp:0<m:=inv_pos.mpr speed
  constructor
  · intro unit
    have unit':b.2=1:=by simpa only [m,inv_inv,inv_one] using congrArg (Inv.inv:ℝ→ℝ) unit
    have all:=line unit'
    refine ⟨all,?_,?_⟩
    · intro v _;refine ⟨v*b.1/T,all.symm ▸ mem_univ _,?_⟩;field_simp [tp.ne',drift.ne']
    · intro r;rw [form,unit,one_mul];field_simp [drift.ne']
  · intro gain o κ A C clock
    have denom:1-m≠0:=sub_ne_zero.mpr gain.symm
    have om:o*(1-m)=b.1:=div_mul_cancel₀ _ denom
    have fixed:f o=o:=by rw [form];nlinarith only [om]
    have ln:Real.log m≠0:=fun eq=>gain (by rw [←Real.exp_log mp,eq,Real.exp_zero])
    have kn:κ≠0:=div_ne_zero ln tp.ne'
    have kt:κ*T=Real.log m:=div_mul_cancel₀ _ tp.ne'
    have law(r:ℝ):A (f r)=m*A r:=by
      dsimp only [A];split <;> rw [form] <;> nlinarith only [om]
    have realiz:C⊆I:=by
      intro r positive
      apply full;change r<f r;rw [form]
      change 0<A r at positive
      dsimp only [A] at positive
      split at positive
      next above=>nlinarith only [om,mul_pos (sub_pos.mpr above) positive]
      next below=>
        have lt:m<1:=lt_of_le_of_ne (le_of_not_gt below) gain
        nlinarith only [om,mul_pos (sub_pos.mpr lt) positive]
    have allA:SurjOn A C (Ioi 0):=by
      intro a pos
      let r:=if 1<m then o+a else o-a
      have read:A r=a:=by by_cases h:1<m <;> simp [A,r,h]
      exact ⟨r,(show 0<A r by rw [read];exact pos),read⟩
    refine ⟨fixed,kn,by rw [kt,Real.exp_log mp],realiz,allA,?_,law,?_⟩
    · intro v _
      obtain ⟨r,rr,rv⟩:=allA (Real.exp_pos (κ*v))
      refine ⟨r,rr,?_⟩
      change Real.log (A r)/κ=v
      rw [rv,Real.log_exp,mul_comm κ v,mul_div_cancel_right₀ _ kn]
    · intro r pos
      have arp:0<A r:=pos
      have moved:0<A (f r):=by rw [law];exact mul_pos mp arp
      refine ⟨moved,?_⟩
      change Real.log (A (f r))/κ=Real.log (A r)/κ+T
      rw [law,Real.log_mul mp.ne' arp.ne',add_div,←kt,mul_comm κ T,mul_div_cancel_right₀ _ kn,add_comm]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_advancing_return_on_an_original_maximal_affine_ray_produces_its_entire_translation_or_dilation_model_and_onto_physical_period_clock
