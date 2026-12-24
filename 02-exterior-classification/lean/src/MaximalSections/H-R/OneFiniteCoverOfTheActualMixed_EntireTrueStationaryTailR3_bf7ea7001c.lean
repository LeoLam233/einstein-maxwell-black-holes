import C30RTod5TheSameBalancedMixedClockAndItsTrueLocalDiagonalConePayTheWholeOriginalStationarySaturationR2
import C30RTod5TheActualNonnegativeEndAtlasGivesOneClockCoverAndPreservesEveryPhysicalBranchForFillingR2

namespace EMClassification.Tod4
open Set Function Metric
open Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

abbrev C30RTod5BalancedNormalCoord := ℝ×ℝ×(ℝ×ℝ)

def C30RTod5ActualMixedDiagonalPrice
    (H:ClassificationInput (M:=M) (S:=S))
    (t ρ:M→ℝ) (b C:ℝ) (p:M) : Prop :=
  let E:=C30RTod5BalancedNormalCoord
  let l:=fun q:M=> -Real.log (ρ q)
  ContMDiffAt STModel RModel ∞ t p ∧ ContMDiffAt STModel RModel ∞ l p ∧
    ∃ F:E→M,F 0=p ∧ MDifferentiableAt 𝓘(ℝ,E) STModel F 0 ∧
      let J:=mfderiv 𝓘(ℝ,E) STModel F 0
      let T:=fderiv ℝ (t∘F) 0
      let L:=fderiv ℝ (l∘F) 0
      Bijective J ∧ T≠0 ∧
      Metric.ball T (b*‖T‖)⊆{a:E→L[ℝ]ℝ|∀v:E,FutureCausal H.g H.timeDirection (F 0) (J v)→0<a v} ∧
      ‖L‖≤C*‖T‖

private theorem c30rTod5_finite_true_mixed_prices_are_monotone
    (H:ClassificationInput (M:=M) (S:=S)) (t ρ:M→ℝ) {b b' C C':ℝ}
    (hb:b≤b') (hC:C'≤C) {p:M} :
    C30RTod5ActualMixedDiagonalPrice H t ρ b' C' p → C30RTod5ActualMixedDiagonalPrice H t ρ b C p := by
  rintro ⟨ts,ls,F,F₀,Fs,J,T,normT,ratio⟩
  exact ⟨ts,ls,F,F₀,Fs,J,T,(Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hb (norm_nonneg _))).trans normT,
    ratio.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩

/-- Around each original compact angular mark the actual balanced
diagonal has a strictly positive aperture on a signed normal room.
The finite choice here is only which genuine chart to use for that
point, never a different radial function, angle or stationary clock.
The minimum aperture and depth then pay the identical original
clock at every real time on the complete deep orbit-space end. -/
theorem c30rTod5_one_finite_cover_of_actual_balanced_angular_rooms_pays_one_complete_original_mixed_clock
    {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {I Y:Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (C₀:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I) (i:I)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Y))
    (room:(C₀.room i : Set (OrbitSpace H.flow H.outside))=e.source)
    (dept:C₀.depth i=fun q=>(e q).1)
    (t ρ:M→ℝ) (G:ℝ→ℝ→Y→M) (P:ℝ→Y→Y) (κ η:ℝ) (ηp:0<η)
    (aff:∀ p∈H.outside,∀s,t (H.flow.eval s p)=s+t p ∧ ρ (H.flow.eval s p)=ρ p)
    (depth:∀p:H.actualOutsideOpen,ρ p.val=Real.exp (-(e (H.actualOrbitProjection p)).1))
    (atDiag:∀ r∈Ioo (0:ℝ) η,∀y,G r r y∈H.outside)
    (pinv:∀s y,P s (P (-s) y)=y)
    (boost:∀s y r,r∈Ioo (0:ℝ) η→
      H.flow.eval s (G r r y)=G (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) (P s y))
    (cover:∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈e.source→
        Real.exp (-(e (H.actualOrbitProjection p)).1)<η→
        ∃ r s:ℝ,∃y:Y,r=Real.exp (-(e (H.actualOrbitProjection p)).1)∧0<r∧r<η∧
          p.val=G (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y)
    (localroom:∀ y:Y,∃ U:Set Y,IsOpen U∧y∈U∧∃ v>0,∃ b>0,∃ C>0,
      ∀z∈U,∀r∈Ioo (0:ℝ) v,C30RTod5ActualMixedDiagonalPrice H t ρ b C (G r r z)) :
    ∃ a≥C₀.start i,∃ A:C30RTod5ActualDeepEndClock adm (C₀.above i a) (C₀.depth i),
      A.t=t ∧ A.ell=(fun p=> -Real.log (ρ p)) := by
  classical
  choose U Uo Uy v vp b bp C Cp paid using localroom
  have full : (univ:Set Y)⊆ ⋃ y:Y,U y := fun y _=>mem_iUnion.mpr ⟨y,Uy y⟩
  obtain ⟨J,Jcover⟩:=isCompact_univ.elim_finite_subcover U Uo full
  have ne : J.Nonempty := by
    obtain ⟨y⟩:= ‹Nonempty Y›
    have hit:=Jcover (mem_univ y)
    simp only [mem_iUnion] at hit
    obtain ⟨z,h,_⟩:=hit
    exact ⟨z,h⟩
  obtain ⟨z,hz⟩:=ne
  let R : Set Y:=↑J
  have nearOn (F:Y→ℝ) : (F '' R).Nonempty:=⟨F z,z,hz,rfl⟩
  obtain ⟨B,Bmem,Blow⟩:= (J.finite_toSet.image b).isCompact.exists_isMinOn (nearOn b) continuous_id.continuousOn
  obtain ⟨V,Vmem,Vlow⟩:= (J.finite_toSet.image v).isCompact.exists_isMinOn (nearOn v) continuous_id.continuousOn
  obtain ⟨D,Dmem,Dhigh⟩:= (J.finite_toSet.image C).isCompact.exists_isMaxOn (nearOn C) continuous_id.continuousOn
  have Bp:0<B := by obtain ⟨x,hx,rfl⟩:=Bmem; exact bp x
  have Vp:0<V := by obtain ⟨x,hx,rfl⟩:=Vmem; exact vp x
  have Dp:0<D := by obtain ⟨x,hx,rfl⟩:=Dmem; exact Cp x
  let w:=min η (min V (Real.exp (-(C₀.start i))))
  have wp:0<w:=lt_min ηp (lt_min Vp (Real.exp_pos _))
  have wη:w≤η:=min_le_left _ _
  have wV:w≤V:=(min_le_right _ _).trans (min_le_left _ _)
  have wh:w≤Real.exp (-(C₀.start i)):=(min_le_right _ _).trans (min_le_right _ _)
  let a:=-Real.log w
  have ad:C₀.start i≤a:=by
    have q:=Real.log_le_log wp wh
    rw [Real.log_exp] at q
    exact neg_le_neg_iff.mp (show -a≤ -(C₀.start i) by simpa [a] using q)
  let A₀:= Classical.choice ‹Nonempty Y›
  let p₀:ℝ→Y→H.actualOutsideOpen:=fun r y=>
    if hr:r∈Ioo 0 η then ⟨G r r y,atDiag r hr y⟩
    else ⟨G (η/2) (η/2) A₀,atDiag (η/2) ⟨half_pos ηp,half_lt_self ηp⟩ A₀⟩
  have p₀val(r:ℝ)(y:Y)(hr:r∈Ioo 0 η):(p₀ r y).val=G r r y:=by rw [show p₀ r y=(if h:r∈Ioo 0 η then ⟨G r r y,atDiag r h y⟩ else ⟨G (η/2) (η/2) A₀,atDiag (η/2) ⟨half_pos ηp,half_lt_self ηp⟩ A₀⟩) from rfl,dif_pos hr]
  have whole:∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈e.source→
        Real.exp (-(e (H.actualOrbitProjection p)).1)<w→
        ∃r∈Ioo (0:ℝ) w,∃y:Y,∃s:ℝ,p.val=H.flow.eval s (p₀ r y).val := by
    intro p pe pw
    obtain ⟨r,s,y,rq,rp,rη,eq⟩:=cover p pe (pw.trans_le wη)
    have rW:r<w:=rq.symm ▸ pw
    have rGood:r∈Ioo 0 η:=⟨rp,rη⟩
    refine ⟨r,⟨rp,rW⟩,P (-s) y,s,?_⟩
    rw [p₀val r (P (-s) y) rGood,boost s (P (-s) y) r rGood,pinv]
    exact eq
  have one:∀r∈Ioo (0:ℝ) w,∀y:Y,
      C30RTod5ActualMixedDiagonalPrice H t ρ B D (p₀ r y).val := by
    intro r rw y
    have h:=Jcover (mem_univ y)
    simp only [mem_iUnion] at h
    obtain ⟨k,hk,hy⟩:=h
    rw [p₀val r y ⟨rw.1,rw.2.trans_le wη⟩]
    have br:B≤b k:=Blow (mem_image_of_mem b hk)
    have Cr:C k≤D:=Dhigh (mem_image_of_mem C hk)
    have vr:V≤v k:=Vlow (mem_image_of_mem v hk)
    exact c30rTod5_finite_true_mixed_prices_are_monotone H t ρ br Cr
      (paid k y hy r ⟨rw.1,rw.2.trans_le (wV.trans vr)⟩)
  let E:=C30RTod5BalancedNormalCoord
  let L:SpaceTimeModel≃L[ℝ]E:=ContinuousLinearEquiv.ofFinrankEq (by simp [SpaceTimeModel,E,C30RTod5BalancedNormalCoord,Module.finrank_prod])
  obtain ⟨A,Ht,Hl⟩:=
    c30rTod5_the_actual_mixed_balanced_diagonal_clock_prices_pay_its_whole_counted_deep_original_saturation
      adm L e w B D wp Bp Dp t ρ p₀ aff depth whole one
  have Ueq:C₀.above i a={q|q∈e.source ∧ Real.exp (-(e q).1)<w} := by
    ext q
    change q∈(C₀.room i : Set _) ∧ a<C₀.depth i q ↔ _
    rw [room,dept]
    change q∈e.source ∧ -Real.log w<(e q).1 ↔ q∈e.source ∧ Real.exp (-(e q).1)<w
    rw [←Real.log_lt_log_iff (Real.exp_pos (-(e q).1)) wp,Real.log_exp]
    constructor
    · rintro ⟨hq,h⟩;exact ⟨hq,by linarith only [h]⟩
    · rintro ⟨hq,h⟩;exact ⟨hq,by linarith only [h]⟩
  refine ⟨a,ad,?_⟩
  rw [Ueq,dept]
  exact ⟨A,Ht,Hl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_finite_cover_of_actual_balanced_angular_rooms_pays_one_complete_original_mixed_clock
