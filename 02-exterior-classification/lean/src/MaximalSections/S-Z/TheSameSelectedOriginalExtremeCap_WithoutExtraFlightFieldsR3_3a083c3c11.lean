import C30RTod5EveryActualAngleOfTheSameSelectedExtremeCapHasItsGenuineTimelikeAlphaVerticalInEveryCanonicalMetricR3
import C30RTod5TheSameActualCorotatingCutRegraphsInTheLiteralCanonicalTensorOfItsOriginalOrSharplyDeformedSpacelikeSection

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PC" => (RModel.prod I₂)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- On this one selected original extreme end, the actual old
stationary product is the real corotating event at every time,
not merely at zero. Its already selected canonical metric and
angular phase therefore produce the same section in fixed
alpha with its exact old depth. This works at parameter one
and at the final sharp parameter, without rescaling the field
or changing the original graph being read. -/
theorem c30rTod5_the_same_original_charged_cap_and_same_clock_pay_the_exact_whole_fixed_alpha_height_of_each_actual_spacelike_canonical_section
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[Nonempty ↥c.val][CompactSpace ↥c.val][PreconnectedSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(p₀:ℝ)(pp:0<p₀)
    (period:∀y∈c.val,F p₀ y=y)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(n:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up p₀ ch D.P u V n 0)
    (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
    (e:OpenPartialHomeomorph Q (ℝ×↥c.val))(l b:ℝ)(target:e.target=Ioi b×ˢ(univ:Set ↥c.val))
    (write:ℝ→↥c.val→M)
    (zero:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=write s y):
    letI:=ch
    letI:=H.actualOrbitChartedSpace
    let j:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • n y)
    ContMDiffOn PC CutModel ∞ e.symm e.target→
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i)(Γ:↥c.val→ℝ)
      (W:(y:↥c.val)→TangentSpace I₂ y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D j write ch A Γ W Φ →
    ∃b':ℝ,l<b' ∧ b<b' ∧
      ∀(s:ℝ),s∈Icc (0:ℝ) 1→∀(u:Q→ℝ)(B:ℝ),0≤B →
      let U:Set (ℝ×↥c.val):=Ioi b'×ˢuniv
      let r:=fun d:ℝ=>Real.exp (-d)
      let σ:=orientedStationaryTime up 1
      let f:=fun z:ℝ×↥c.val=>σ*u (e.symm z)
      let S:=fun q:Q=>(N.product (u q,q)).val
      ContMDiff CutModel RModel ∞ u →
      (∀z∈U,|r z.1*u (e.symm z)|≤B) →
      (∀z∈U,∀w:TangentSpace CutModel (e.symm z),
        let q:=e.symm z
        let v:=mfderiv CutModel STModel S q w
        0≤c30rGlobalSharpTensor Qe s (S q) v v) →
      ∃h:ℝ×↥c.val→ℝ,ContMDiffOn PC RModel ∞ h U ∧
        (∀z∈U,|r z.1*h z|≤B) ∧
        let A:=fun z:ℝ×↥c.val=>(z.1,Φ (D.P.eval (f z) z.2,r z.1*f z))
        let R:=fun z:ℝ×↥c.val=>(z.1,D.P.eval (-h z) (Φ (z.2,-(r z.1*h z))))
        EqOn (h∘A) f U ∧ EqOn (f∘R) h U :=by
  classical
  letI:=ch
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  intro j es A Γ W Φ complete
  obtain ⟨η,ηp,m,mp,vertical⟩:=
    c30rTod5_the_same_registered_extreme_cap_owns_a_true_timelike_fixed_alpha_vertical_at_every_actual_angle_and_every_real_time
      N Qe qa qb qψ R c D up p₀ pp period ch u V n model cycles e l write zero A Γ W Φ complete
  obtain ⟨_,gs,gp,_,_,invP,_,_,Φs,Φ₀,integral,Φa,inv,_,_,_,comm,wr⟩:=complete
  have ps:ContMDiff PC I₂ ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,pS,_,_,_,_,_⟩:=model
    exact pS
  let σ:=orientedStationaryTime up 1
  let G(r t:ℝ)(y:↥c.val):M:=let a:=Φ (y,-Real.log r);j (Γ a*r) (t-1/r,a)
  have event(d:ℝ)(hd:d>l)(y:↥c.val):(N.product (0,e.symm (d,y))).val=
      j (Γ y*Real.exp (-d)) (-Real.exp d,Φ (y,d)):=(zero d hd y).trans (wr d y)
  have flight:∃width>0,∀r∈Ioo (0:ℝ) width,∀t y,H.flow.eval t (G r 0 y)=G r (σ*t) (D.P.eval (σ*t) y):=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,δ,dp,fl⟩:=model
    have fly:∀r∈Ioo (0:ℝ) δ,∀y:ℝ×↥c.val,∀s,j r (y.1+s,D.P.eval s y.2)=H.flow.eval (orientedStationaryTime up s) (j r y):=by
      intro r hr y s
      exact (fl r ⟨(neg_lt_zero.mpr dp).trans hr.1,hr.2⟩ y).2.1 s
    obtain ⟨Amax,bound⟩:=(isCompact_range gs.continuous).bddAbove
    let C:=max Amax 0+1
    have Cp:0<C:=by have z:=le_max_right Amax (0:ℝ);dsimp [C];linarith
    refine ⟨δ/C,div_pos dp Cp,?_⟩
    intro x hx t y
    let y₀:=Φ (y,-Real.log x)
    have byΓ:Γ y₀≤C:=((bound ⟨y₀,rfl⟩).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hr:Γ y₀*x∈Ioo (0:ℝ) δ:=
      ⟨mul_pos (gp _) hx.1,(mul_le_mul_of_nonneg_right byΓ hx.1.le).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ Cp).mp hx.2)⟩
    have tsg:orientedStationaryTime up (σ*t)=t:=by cases up <;>simp [σ,orientedStationaryTime]
    have raw:=fly (Γ y₀*x) hr (-1/x,y₀) (σ*t)
    change H.flow.eval t (j (Γ y₀*x) (0-1/x,y₀))=j (Γ (Φ (D.P.eval (σ*t) y,-Real.log x))*x) (σ*t-1/x,Φ (D.P.eval (σ*t) y,-Real.log x))
    rw [←comm,invP]
    rw [tsg] at raw
    have vt:(-1:ℝ)/x+σ*t=σ*t-1/x:=by ring
    have vz:(0:ℝ)-1/x=(-1)/x:=by ring
    rw [vz]
    simpa only [Prod.fst,Prod.snd,vt] using raw.symm
  obtain ⟨width,wp,fl⟩:=flight
  let Δ:=min η width
  have Δp:0<Δ:=lt_min ηp wp
  let b':=max (max b l) (-Real.log Δ)+1
  have bp:b<b':=((le_max_left b l).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have lp:l<b':=((le_max_right b l).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have bd:Real.exp (-b')≤Δ:=by
    have h:-Real.log Δ≤max (max b l) (-Real.log Δ):=le_max_right _ _
    have q: -b'≤Real.log Δ:=by dsimp only [b'];linarith only [h]
    have d:=Real.exp_le_exp.mpr q
    rwa [Real.exp_log Δp] at d
  have ss:σ*σ=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have orient(t:ℝ):σ*t=orientedStationaryTime up t:=by cases up <;> simp [σ,orientedStationaryTime]
  have atTime (r:ℝ)(rr:r∈Ioo (0:ℝ) Δ)(t:ℝ)(y:↥c.val):
      G r t y=H.flow.eval (σ*t) (G r 0 (D.P.eval (-t) y)):=by
    have h:=fl r ⟨rr.1,rr.2.trans_le (min_le_right _ _)⟩ (σ*t) (D.P.eval (-t) y)
    have st:σ*(σ*t)=t:=by rw [←mul_assoc,ss,one_mul]
    rw [st,←D.P.add,add_neg_cancel,D.P.zero] at h
    exact h.symm
  have equiv:∀r∈Ioo (0:ℝ) Δ,∀t v y,G r (t+orientedStationaryTime up v) (D.P.eval (orientedStationaryTime up v) y)=
      H.flow.eval v (G r t y):=by
    intro r rr t v y
    rw [atTime r rr (t+orientedStationaryTime up v),atTime r rr t,←H.flow.add]
    have eq:σ*(t+orientedStationaryTime up v)=v+σ*t:=by rw [←orient,mul_add,←mul_assoc σ σ v,ss,one_mul,add_comm]
    have pr: -(t+orientedStationaryTime up v)+orientedStationaryTime up v= -t:=by ring
    rw [eq,←D.P.add,pr]
  let oldT:=c30rTod5OriginalADMAffineClock N
  have time(p:H.actualOutsideOpen):N.product.symm p=(oldT p.val,H.actualOrbitProjection p):=by
    apply Prod.ext
    · change (N.product.symm p).1=c30rTod5OriginalADMAffineClock N p.val
      symm
      exact Tod3.Recovery.actual_recovery_extended_DOC_read_on_its_physical_source H 0
        (fun x:H.actualOutsideOpen=>(N.product.symm x).1) p
    · have hp:=N.orbit (N.product.symm p).1 (N.product.symm p).2
      change H.actualOrbitProjection (N.product (N.product.symm p))=(N.product.symm p).2 at hp
      rw [N.product.apply_symm_apply] at hp
      exact hp.symm
  have z₀:∀d>b',∀y:↥c.val,
      let p:=j (Γ y*Real.exp (-d)) (-Real.exp d,Φ (y,d))
      ∃hp:p∈H.outside,e.symm (d,y)=H.actualOrbitProjection ⟨p,hp⟩ ∧ oldT p=0:=by
    intro d hd y p
    let q:=N.product (0,e.symm (d,y))
    have eq:q.val=p:=event d (lp.trans hd) y
    have hp:p∈H.outside:=eq ▸ (show q.val∈H.outside from q.property)
    let w:H.actualOutsideOpen:=⟨p,hp⟩
    have same:q=w:=Subtype.ext eq
    have fact:=time q
    rw [N.product.symm_apply_apply] at fact
    have pr := congrArg Prod.snd fact
    have tr := congrArg Prod.fst fact
    refine ⟨hp,?_,?_⟩
    · change e.symm (d,y)=H.actualOrbitProjection w
      rw [←same];exact pr
    · change oldT w.val=0
      rw [←same];exact tr.symm
  have Vtarget:(Ioi b'×ˢ(univ:Set ↥c.val))⊆e.target:=by
    intro z hz
    rw [target]
    exact ⟨bp.trans hz.1,mem_univ _⟩
  refine ⟨b',lp,bp,?_⟩
  intro s ss₀ height B B₀ U r β f S hs size sp
  have field:∀r∈Ioo (0:ℝ) Δ,∀t:ℝ,∀y:↥c.val,∃i:↥c.val,y∈(chartAt Ω i).source ∧
      let z:=originalChargedNativePhaseVector (t,r,chartAt Ω i y)
      let X:=originalChargedScaledCorotatingEvent j i Γ Φ 1
      let w:=mfderiv I₂ I₂ (chartAt Ω i) y (W y)
      let v:=mfderiv NativeSpaceTimeModel STModel X z (originalSharpExtremeTimeMinusDriftTangent r w)
      c30rGlobalSharpTensor Qe s (X z) v v<0:=by
    intro r rr t y
    obtain ⟨i,src,neg⟩:=vertical r ⟨rr.1,rr.2.trans_le (min_le_left _ _)⟩ s ss₀ t y
    exact ⟨i,src,neg.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr mp) (sq_pos_of_pos rr.1))⟩
  exact c30rTod5_the_actual_stationary_or_sharp_spacelike_section_of_one_extreme_rim_has_its_own_smooth_fixed_alpha_height_in_the_very_same_written_physical_metric
    N (c30rGlobalSharpTensor Qe s) oldT time e b' Δ bd up D.P.eval j Γ Φ W ps Φs D.P.zero D.P.add Φ₀ Φa integral inv z₀ Vtarget field height B B₀ equiv es hs size sp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_original_charged_cap_and_same_clock_pay_the_exact_whole_fixed_alpha_height_of_each_actual_spacelike_canonical_section
