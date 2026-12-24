import TOD4_TOD5_S1_ACTUAL_ROUGH_FROZEN_CONE_AND_NULL_FACE_CHORD_R4
import TOD4_TOD5_S1_ACTUAL_TRUE_WEDGE_NO_TURN_FROM_SAME_TWO_CONTACTS_R4
import Mathlib.Topology.Order.IntermediateValue

open Set Filter Function Metric Asymptotics
open scoped Topology RealInnerProductSpace
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Read the two equal magnitudes of native time on the same physical
rough arc. With its limiting cone displacement and the two actual
null face jets, they provide the near-corner opposite endpoints of
C30R's chord contradiction. No differentiability of that arc at the
turn, choice of separate time parameters, or fictitious extension of
either causal half into the other sheet enters the inference. -/
theorem actualS1_rough_two_sheet_turn_has_same_opposite_clock_chord_endpoints
    (u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (lo hi f : E→ℝ) (lo0 : lo 0=0) (hi0 : hi 0=0)
    (LD : HasFDerivAt lo (innerSL ℝ v) (0:E)) (HD : HasFDerivAt hi (innerSL ℝ u) (0:E))
    (σ : ℝ→E) (τ : ℝ→ℝ) (a : ℝ) (σa : σ a=0) (τa : τ a=0)
    (σC : ContinuousAt σ a) (τC : Continuous τ)
    (pos : ∀ᶠ s in 𝓝[>] a, 0<τ s ∧ f (σ s)=τ s ∧ hi (σ s)=τ s)
    (neg : ∀ᶠ s in 𝓝[<] a, τ s<0 ∧ f (σ s)=τ s ∧ lo (σ s)=τ s)
    (price : ∀ δ>0,∀ᶠ s in 𝓝 a,‖σ s‖≤(1+δ)*|τ s|) :
    ∀ η>0,∀ R>0,∃ t∈Ioo (0:ℝ) R,∃ p q : E,
      p∈ball 0 R ∧ q∈ball 0 R ∧ f p=t ∧ f q= -t ∧
      ‖p-t • u‖≤η*t ∧ ‖q-t • (-v)‖≤η*t := by
  intro η η0 R R0
  have vneg : ‖-v‖=1 := by rw [norm_neg,hv]
  obtain ⟨δp,δp0,pJ⟩ := actualS1_same_null_face_chord_jet_from_cone_and_graph u hu η η0
  obtain ⟨δm,δm0,mJ⟩ := actualS1_same_null_face_chord_jet_from_cone_and_graph (-v) vneg η η0
  have hb : ∀ᶠ s in 𝓝 a, |hi (σ s)-inner ℝ u (σ s)|≤δp*‖σ s‖ := by
    have W : ∀ᶠ x in 𝓝 (0:E), |hi x-inner ℝ u x|≤δp*‖x‖ := by
      simpa only [hi0,sub_zero,Real.norm_eq_abs,innerSL_apply_apply] using HD.isLittleO.bound δp0
    have C : Tendsto σ (𝓝 a) (𝓝 (0:E)) := by
      simpa only [σa] using σC.tendsto
    exact C.eventually W
  have lb : ∀ᶠ s in 𝓝 a, |lo (σ s)-inner ℝ v (σ s)|≤δm*‖σ s‖ := by
    have W : ∀ᶠ x in 𝓝 (0:E), |lo x-inner ℝ v x|≤δm*‖x‖ := by
      simpa only [lo0,sub_zero,Real.norm_eq_abs,innerSL_apply_apply] using LD.isLittleO.bound δm0
    have C : Tendsto σ (𝓝 a) (𝓝 (0:E)) := by
      simpa only [σa] using σC.tendsto
    exact C.eventually W
  have near : ∀ᶠ s in 𝓝 a, σ s∈ball 0 R := by
    have C : Tendsto σ (𝓝 a) (𝓝 (0:E)) := by
      simpa only [σa] using σC.tendsto
    exact C.eventually (ball_mem_nhds _ R0)
  have Po : ∀ᶠ s in 𝓝 a,a<s→0<τ s ∧ f (σ s)=τ s ∧ hi (σ s)=τ s :=
    eventually_nhdsWithin_iff.mp pos
  have No : ∀ᶠ s in 𝓝 a,s<a→τ s<0 ∧ f (σ s)=τ s ∧ lo (σ s)=τ s :=
    eventually_nhdsWithin_iff.mp neg
  obtain ⟨r,r0,W⟩ := Metric.eventually_nhds_iff.mp
    (Po.and (No.and (near.and (hb.and (lb.and ((price δp δp0).and (price δm δm0)))))))
  let L := a-r/2
  let U := a+r/2
  have La : L<a := by dsimp only [L]; linarith only [r0]
  have aU : a<U := by dsimp only [U]; linarith only [r0]
  have band (s : ℝ) (S : s∈Icc L U) : dist s a<r := by
    rw [Real.dist_eq,abs_lt]
    have b₁ : a-r/2≤s := S.1
    have b₂ : s≤a+r/2 := S.2
    constructor <;> linarith only [r0,b₁,b₂]
  have Upos : 0<τ U := ((W (band U ⟨La.le.trans aU.le,le_rfl⟩)).1 aU).1
  have Lneg : τ L<0 := ((W (band L ⟨le_rfl,La.le.trans aU.le⟩)).2.1 La).1
  let d := min R (min (τ U) (-τ L))
  let t := d/2
  have d0 : 0<d := lt_min R0 (lt_min Upos (neg_pos.mpr Lneg))
  have t0 : 0<t := half_pos d0
  have tr : t<R := (half_lt_self d0).trans_le (min_le_left _ _)
  have tU : t≤τ U := (half_le_self d0.le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ltL : t≤ -τ L :=
   
    ((half_le_self d0.le).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have tL : τ L≤ -t := by linarith only [ltL]
  obtain ⟨p,pI,pT⟩ := intermediate_value_Icc aU.le (τC.continuousOn : ContinuousOn τ (Icc a U))
    (show t∈Icc (τ a) (τ U) by rw [τa]; exact ⟨t0.le,tU⟩)
  obtain ⟨q,qI,qT⟩ := intermediate_value_Icc La.le (τC.continuousOn : ContinuousOn τ (Icc L a))
    (show -t∈Icc (τ L) (τ a) by rw [τa]; exact ⟨tL,neg_nonpos.mpr t0.le⟩)
  have ap : a<p := lt_of_le_of_ne pI.1 (fun h => t0.ne' (pT.symm.trans (h ▸ τa)))
  have qa : q<a := lt_of_le_of_ne qI.2 (fun h => (neg_lt_zero.mpr t0).ne (qT.symm.trans (h.symm ▸ τa)))
  obtain ⟨P,_,Pball,Hp,_,Pcone,_⟩ := W (band p ⟨La.le.trans ap.le,pI.2⟩)
  obtain ⟨_,Q,Qball,_,Lq,_,Qcone⟩ := W (band q ⟨qI.1,qa.le.trans aU.le⟩)
  obtain ⟨_,Fp,Hp'⟩ := P ap
  obtain ⟨_,Fq,Lq'⟩ := Q qa
  refine ⟨t,⟨t0,tr⟩,σ p,σ q,Pball,Qball,Fp.trans pT,Fq.trans qT,pJ t (σ p) t0 ?_ ?_,mJ t (σ q) t0 ?_ ?_⟩
  · simpa only [pT,abs_of_pos t0] using Pcone
  · simpa only [Hp',pT] using Hp
  · simpa only [qT,abs_neg,abs_of_pos t0] using Qcone
  · rw [Lq',qT] at Lq
    rw [inner_neg_left,show t - -inner ℝ v (σ q) = -(-t-inner ℝ v (σ q)) by ring,abs_neg]
    exact Lq

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_rough_two_sheet_turn_has_same_opposite_clock_chord_endpoints
