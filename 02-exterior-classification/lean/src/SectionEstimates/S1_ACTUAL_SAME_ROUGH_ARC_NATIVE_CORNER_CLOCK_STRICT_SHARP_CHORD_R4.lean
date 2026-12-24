import TOD4_TOD5_S1_ACTUAL_ROUGH_ARC_RECHART_KEEPS_LIPSCHITZ_INJECTIVE_AND_CAUSAL_R2
import TOD4_TOD5_S1_ACTUAL_RETAINED_LORENTZ_FRAME_COMPARES_TRUE_ORIGINAL_CONES_R3
import TOD4_TOD5_S1_ACTUAL_ROUGH_FROZEN_CONE_AND_NULL_FACE_CHORD_R4

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2000000 in
/-- In the normalized chart at an actual interior event of the
same native rough arc, the true coordinate clock strictly increases
locally. The physical spatial displacement satisfies the limiting
sharp cone price. Both claims are on the same arc, not separately
chosen one-sided extensions. -/
theorem ClassificationInput.actualS1_same_original_rough_arc_corner_clock_strict_and_sharp_chord
    (H : ClassificationInput (M:=M) (S:=S)) {Γ : Set M} {b : ℝ→M} {l a : ℝ}
    (arc : ActualS1SameOriginalRoughCausalArc H Γ b l) (aI : a∈Ioo (0:ℝ) l)
    (A : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (N : ∀ u v,chartB (coordTensor H.g (b a)) (extChartAt STModel (b a) (b a)) (A u) (A v)=
      -u.1*v.1+inner ℝ u.2 v.2)
    (F : ChartTimelike (coordTensor H.g (b a)) (writtenTime H.timeDirection (b a))
      (extChartAt STModel (b a) (b a)) (A (1,0))) :
    let p := b a
    let e := extChartAt STModel p
    let z := e p
    let σ := fun s=>(A.symm (e (b s)-z)).2
    let τ := fun s=>(A.symm (e (b s)-z)).1
    σ a=0 ∧ τ a=0 ∧ ContinuousAt σ a ∧
    (∃ ρ>0,ContinuousOn τ (ball a ρ)) ∧
    (∀ᶠ s in 𝓝[>] a,0<τ s) ∧ (∀ᶠ s in 𝓝[<] a,τ s<0) ∧
    ∀ ε>0,∀ᶠ s in 𝓝 a,‖σ s‖≤(1+ε)*|τ s| := by
  intro p e z σ τ
  let w := e∘b
  let T := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).comp A.symm.toContinuousLinearMap
  let X := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp A.symm.toContinuousLinearMap
  have W0 : w a=z := rfl
  have σ0 : σ a=0 := by change X (w a-z)=0; rw [W0,sub_self,map_zero]
  have τ0 : τ a=0 := by change T (w a-z)=0; rw [W0,sub_self,map_zero]
  obtain ⟨r,r0,K,_sub,src,lip,inj,jet⟩ :=
    H.actualS1_same_original_rough_arc_keeps_native_lipschitz_and_ae_causality_in_chosen_chart arc aI p
      (mem_extChartAt_source p)
  have WC := lip.continuousOn
  have wr : ContinuousAt w a := (WC a (mem_ball_self r0)).continuousAt (ball_mem_nhds _ r0)
  have σC : ContinuousAt σ a := X.continuous.continuousAt.comp (wr.sub continuousAt_const)
  have τC : ContinuousOn τ (ball a r) := T.continuous.comp_continuousOn (WC.sub continuousOn_const)
  have P (ε : ℝ) (ε0 : 0<ε) : ∃ ρ>0,∀ s∈ball a ρ,∀ t∈ball a ρ,s<t→
      τ s<τ t ∧ ‖σ t-σ s‖≤(1+ε)*(τ t-τ s) := by
    have near := H.actualS1_original_retained_lorentz_frame_compares_same_native_future_cones p A N F ε ε0
    have wh : Tendsto w (𝓝 a) (𝓝 z) := by simpa only [W0] using wr.tendsto
    obtain ⟨ρ,ρ0,small⟩ := Metric.eventually_nhds_iff.mp
      ((wh.eventually near).and (show ∀ᶠ s in 𝓝 a,s∈ball a r from ball_mem_nhds _ r0))
    let I := Ioo (a-ρ) (a+ρ)
    have Ieq : I=ball a ρ := (Real.ball_eq_Ioo a ρ).symm
    have toR : I⊆ball a r := by
      rw [Ieq]
      exact fun _ x=>(small x).2
    have J : ∀ᵐ s ∂(volume : Measure ℝ),s∈I→DifferentiableAt ℝ w s ∧
        deriv w s∈actualFrozenCausalCone T X (1+ε) := by
      filter_upwards [jet] with s j S
      have A' := j (toR S)
      have H := (small (show s∈ball a ρ by rwa [Ieq] at S)).1.2.1 (deriv w s) A'.2
      exact ⟨A'.1,H.1.le,H.2⟩
    refine ⟨ρ,ρ0,fun s S t U st=>?_⟩
    have sI : s∈I := Ieq.symm ▸ S
    have tI : t∈I := Ieq.symm ▸ U
    have D := actualS1_frozen_cone_ae_native_velocities_bound_same_physical_displacement
      T X w (a-ρ) (a+ρ) (1+ε) (by positivity) (lip.mono toR) J s t sI tI st.le
    have ts : 0<T (w t-w s) := by
      by_contra! no
      have zero : T (w t-w s)=0 := le_antisymm no D.1
      have IX : X (w t-w s)=0 := by
        have Q := D.2
        change ‖X (w t-w s)‖≤(1+ε)*T (w t-w s) at Q
        rw [zero,mul_zero] at Q
        exact norm_eq_zero.mp (le_antisymm Q (norm_nonneg _))
      have eq : A.symm (w t-w s)=0 := Prod.ext zero IX
      have q : w t=w s := sub_eq_zero.mp (A.symm.injective (eq.trans (A.symm.map_zero).symm))
      have E : b t=b s := e.injOn (src (toR tI)) (src (toR sI)) q
      exact st.ne' (inj (toR tI) (toR sI) E)
    have Te : T (w t-w s)=τ t-τ s := by
      change T (w t-w s)=T (w t-z)-T (w s-z)
      simp only [map_sub]
      ring
    have Xe : X (w t-w s)=σ t-σ s := by
      change X (w t-w s)=X (w t-z)-X (w s-z)
      simp only [map_sub]
      abel
    have D' := D.2
    rw [Te] at ts
    change ‖X (w t-w s)‖≤(1+ε)*T (w t-w s) at D'
    rw [Te,Xe] at D'
    exact ⟨sub_pos.mp ts,D'⟩
  obtain ⟨ρ,ρ0,J⟩ := P 1 (by norm_num)
  have sgnP : ∀ᶠ s in 𝓝[>] a,0<τ s := by
    filter_upwards [(show ∀ᶠ s in 𝓝 a,s∈ball a ρ from ball_mem_nhds _ ρ0).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s S H
    rw [←τ0]
    exact (J a (mem_ball_self ρ0) s S H).1
  have sgnN : ∀ᶠ s in 𝓝[<] a,τ s<0 := by
    filter_upwards [(show ∀ᶠ s in 𝓝 a,s∈ball a ρ from ball_mem_nhds _ ρ0).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s S H
    rw [←τ0]
    exact (J s S a (mem_ball_self ρ0) H).1
  refine ⟨σ0,τ0,σC,⟨r,r0,τC⟩,sgnP,sgnN,fun ε ε0=>?_⟩
  obtain ⟨δ,δ0,Pδ⟩ := P ε ε0
  filter_upwards [ball_mem_nhds a δ0] with s S
  rcases lt_trichotomy a s with g|g|g
  · obtain ⟨t,d⟩ := Pδ a (mem_ball_self δ0) s S g
    rw [σ0,τ0,sub_zero,sub_zero] at d
    rw [τ0] at t
    rwa [abs_of_pos t]
  · rw [←g,σ0,τ0,norm_zero,abs_zero,mul_zero]
  · obtain ⟨t,d⟩ := Pδ s S a (mem_ball_self δ0) g
    rw [σ0,τ0,zero_sub,zero_sub,norm_neg] at d
    rw [τ0] at t
    rwa [abs_of_neg t]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_rough_arc_corner_clock_strict_and_sharp_chord

