import C30RTod5TheRealTwoAxisFlightReadsTheOldStationaryProductAsTheVerySameSignedRindlerTransitionOnAnOpenGerm

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S]
  [ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- Cancel the original angular movement before transporting the
stationary clock in the actual retained part. Its tangent is exactly
the real Rindler time leg, on the same original chart at its actual
unclipped positive radius. -/
theorem c30rTod5_the_real_unmodified_mixed_strip_has_its_physical_time_one_direction_from_the_same_corotating_normal_flight
    {C K:Type*}[TopologicalSpace C][TopologicalSpace K](mark:C≃ₜK)
    (G:Ω×K→M)(κ η:ℝ)(P:StationaryFlow C)
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=
        G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
    (i:K)(A:OriginalCountedPhysicalRindlerPatch H G κ i)
    (r:ℝ)(rp:r∈Ioo (0:ℝ) η)(y:C)(ys:mark y∈A.θ.source):
    let z:=c30rTod5CanonicalTravelSlots.symm (r,r,A.θ (mark y))
    let c(t:ℝ):M:=H.flow.eval t (G ((r,r),mark (P.eval (-t) y)))
    z∈A.O→
    c30rTod5MixedNativeTravelGram κ (restMassActualNativeSpacetimeTensorPull A.X H.g) z 0 0<0 →
    MDifferentiableAt RModel STModel c 0 ∧ H.g (c 0) (velocity c 0) (velocity c 0)<0:=by
  intro z c zs pp
  let D:=c30rTod5CanonicalTravelSlots
  let ρ(t:ℝ):Ω:=(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))
  let f(t:ℝ):E:=D.symm ((ρ t).1,(ρ t).2,A.θ (mark y))
  have ρ₀:ρ 0=(r,r):=by simp [ρ]
  have f₀:f 0=z:=by unfold f;rw [ρ₀] <;> rfl
  have ρC:Continuous ρ:=by unfold ρ;fun_prop
  have fc:Continuous f:=D.symm.continuous.comp (ρC.fst.prodMk (ρC.snd.prodMk continuous_const))
  have U:∀ᶠ t:ℝ in 𝓝 0,ρ t∈truePositiveNormalSquare η:=
    ρC.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (ρ₀.symm ▸ ⟨rp,rp⟩))
  have V:∀ᶠ t:ℝ in 𝓝 0,f t∈A.O:=fc.continuousAt (A.O.isOpen.mem_nhds (f₀.symm ▸ zs))
  have read (t:ℝ):(f t) 0=(ρ t).1 ∧ (f t) 1=(ρ t).2 ∧ ((f t) 2,(f t) 3)=A.θ (mark y):=
    ⟨rfl,rfl,rfl⟩
  have eq:c=ᶠ[𝓝 0] A.X∘f:=by
    filter_upwards [U,V] with t I O
    have h:P.eval t (P.eval (-t) y)=y:=by rw [←P.add,add_neg_cancel,P.zero]
    have H:=flight r rp t (P.eval (-t) y) I
    rw [h] at H
    have R:=read t
    obtain ⟨_,_,W,_,_⟩:=A.positive_room (f t) O (R.1.symm ▸ I.1.1) (R.2.1.symm ▸ I.2.1)
    change c t=A.X (f t)
    rw [W,R.1,R.2.1,R.2.2,A.θ.left_inv ys]
    exact H
  have ax:MDifferentiableAt STModel STModel A.X z:=by
    have RR:=read 0
    rw [f₀,ρ₀] at RR
    exact (A.positive_room z zs (RR.1.symm ▸ rp.1) (RR.2.1.symm ▸ rp.1)).1.1.mdifferentiableAt (by simp)
  have H₀:HasDerivAt (fun t:ℝ=>r*Real.exp (κ*t)) (r*κ) 0:=by
    convert ((Real.hasDerivAt_exp (κ*(0:ℝ))).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul κ)).const_mul r using 1 <;> first | rfl | simp [id]
  have H₁:HasDerivAt (fun t:ℝ=>r*Real.exp (-(κ*t))) (r*(-κ)) 0:=by
    convert ((Real.hasDerivAt_exp (-(κ*(0:ℝ)))).comp 0 (((hasDerivAt_id (0:ℝ)).const_mul κ).neg)).const_mul r using 1 <;> first | rfl | simp [id]
  have rf:HasDerivAt f (D.symm (r*κ,r*(-κ),0)) 0:=
    (D.symm:(ℝ×ℝ×Ω)→L[ℝ]E).hasFDerivAt.comp_hasDerivAt 0
      (H₀.prodMk (H₁.prodMk (hasDerivAt_const (0:ℝ) (A.θ (mark y)))))
  have leg:fderiv ℝ f 0 1=r • c30rTod5MixedNativeTravelLeg κ 0:=by
    rw [rf.hasFDerivAt.fderiv]
    change (1:ℝ) • D.symm (r*κ,r*(-κ),0)=_
    rw [one_smul]
    change WithLp.toLp 2 ![r*κ,r*(-κ),0,0]=_
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [c30rTod5MixedNativeTravelLeg,eAxis] <;> ring
  have ax':MDifferentiableAt STModel STModel A.X (f 0):=f₀.symm ▸ ax
  have fD:MDifferentiableAt RModel STModel f 0:=rf.differentiableAt.mdifferentiableAt
  have cD:MDifferentiableAt RModel STModel c 0:=(ax'.comp 0 fD).congr_of_eventuallyEq eq
  refine ⟨cD,?_⟩
  have c0:c 0=A.X z:=eq.eq_of_nhds.trans (congrArg A.X f₀)
  have vel:velocity c 0=r • mfderiv STModel STModel A.X z (c30rTod5MixedNativeTravelLeg κ 0):=by
    have C:=eq.mfderiv_eq (I:=RModel) (I':=STModel)
    rw [mfderiv_comp 0 ax' fD,mfderiv_eq_fderiv] at C
    change mfderiv RModel STModel c 0 1=_
    rw [C]
    change (mfderiv STModel STModel A.X (f 0):E→L[ℝ]E) (fderiv ℝ f 0 1)=_
    rw [leg,f₀]
    let d:E→L[ℝ]E:=mfderiv STModel STModel A.X z
    exact d.map_smul r (c30rTod5MixedNativeTravelLeg κ 0)
  change chartB (restMassActualNativeSpacetimeTensorPull A.X H.g) z
    (c30rTod5MixedNativeTravelLeg κ 0) (c30rTod5MixedNativeTravelLeg κ 0)<0 at pp
  rw [Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings] at pp
  let k:E:=mfderiv STModel STModel A.X z (c30rTod5MixedNativeTravelLeg κ 0)
  let g:E→L[ℝ]E→L[ℝ]ℝ:=H.g (A.X z)
  have p:g k k<0:=pp
  rw [vel,c0]
  change g (r • k) (r • k)<0
  have a:g (r • k)=r • g k:=g.map_smul r k
  have b:g k (r • k)=r • g k k:=(g k).map_smul r k
  rw [a,ContinuousLinearMap.smul_apply,b]
  exact mul_neg_of_pos_of_neg rp.1 (mul_neg_of_pos_of_neg rp.1 p)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_unmodified_mixed_strip_has_its_physical_time_one_direction_from_the_same_corotating_normal_flight
