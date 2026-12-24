import C30RTod5TheSameSignedPhysicalWriterSuppliesContinuousPulledQuadraticConeAndOriginalObserverR3
import C30RTod5TheOriginalTwoNormalReadingsPayTheActualBalancedClockConeAndBothTrueScalarGermsR5
import C30RTod5OneFiniteCoverOfTheActualMixedAngularComponentPaysTheSameRelativeClockOnItsEntireTrueStationaryTailR3

namespace EMClassification.Tod4
open Set Function Filter Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => C30RTod5BalancedNormalCoord
local notation "I₄" => 𝓘(ℝ,E)

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The local inverse of a single *actual signed physical* double
normal chart supplies both coordinate readers all the way down to
the true zero event. Hence the two logarithms have the same locally
uniform relative cone price on its whole small balanced diagonal.
The assumptions about the plane at zero are the original physical
axis columns, not assumptions about temporal gradients at r>0. -/
theorem c30rTod5_one_bismooth_actual_normal_room_at_the_old_axis_origin_gives_the_true_clock_price_on_an_open_balanced_diagonal
    (H:ClassificationInput (M:=M) (S:=S))
    (F:OpenPartialHomeomorph C30RTod5BalancedNormalCoord M)
    (V:Set C30RTod5BalancedNormalCoord) (vOpen:IsOpen V) (vSub:V⊆F.source)
    (x₀:C30RTod5BalancedNormalCoord) (xV:x₀∈V) (p:M) (κ:ℝ) (kp:0<κ)
    (near:MapsTo F V (extChartAt STModel p).source)
    (fs:ContMDiffOn 𝓘(ℝ,C30RTod5BalancedNormalCoord) STModel ∞ F V)
    (invS:∀ x∈V,ContMDiffAt STModel 𝓘(ℝ,C30RTod5BalancedNormalCoord) ∞ F.symm (F x))
    (t ρ:M→ℝ)
    (reads:∀ x∈V,0<x.1→0<x.2.1→
      t (F x)=(Real.log x.1-Real.log x.2.1)/(2*κ) ∧ ρ (F x)=Real.sqrt (x.1*x.2.1)) :
    let J:=mfderiv 𝓘(ℝ,C30RTod5BalancedNormalCoord) STModel F x₀
    let k:=J (1,(0,0))
    let n:=J (0,(1,0))
    H.g (F x₀) k k=0 ∧ H.g (F x₀) n n=0 ∧ 0<H.g (F x₀) k n ∧
    FutureCausal H.g H.timeDirection (F x₀) k ∧ FutureCausal H.g H.timeDirection (F x₀) (-n) ∧
    (∀z:ℝ×ℝ,H.g (F x₀) (J (0,(0,z))) k=0 ∧ H.g (F x₀) (J (0,(0,z))) n=0) →
    ∃ U:Set C30RTod5BalancedNormalCoord,IsOpen U ∧ x₀∈U ∧ U⊆V ∧ ∃ b>0,∃ C>0,
      ∀x∈U,∀r>0,x.1=r→x.2.1=r→C30RTod5ActualMixedDiagonalPrice H t ρ b C (F x) := by
  classical
  intro J₀ k n axis
  let K:Set ↥V:={⟨x₀,xV⟩}
  let addx := fun (x:↥V)(u:E)=>x.val+u
  let Kf := fun (x:↥V)(u:E)=>F (addx x u)
  let L : E→E→L[ℝ]SpaceTimeModel:=fun x:E=>mfderiv I₄ STModel F x
  let L' : M→SpaceTimeModel→L[ℝ]E:=fun y:M=>mfderiv STModel I₄ F.symm y
  let A:=fun q:M=>(F.symm q).1
  let B:=fun q:M=>(F.symm q).2.1
  let da:=ContinuousLinearMap.fst ℝ ℝ (ℝ×(ℝ×ℝ))
  let db: E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×(ℝ×ℝ)))
  have tr(x:↥V):HasFDerivAt (addx x) (ContinuousLinearMap.id ℝ E) 0:=
    (hasFDerivAt_id (0:E)).const_add x.val
  have tp(x:↥V):Kf x 0=F x.val:=by simp [Kf,addx]
  have co(x:↥V):F x.val∈F.target:=F.map_source (vSub x.property)
  have ff(x:↥V):ContMDiffAt I₄ STModel ∞ F x.val:=fs.contMDiffAt (vOpen.mem_nhds x.property)
  have fi(x:↥V):ContMDiffAt STModel I₄ ∞ F.symm (F x.val):=invS x.val x.property
  have sf(x:↥V):ContMDiffAt I₄ STModel ∞ (Kf x) 0:=by
    have smooth:ContDiffAt ℝ ∞ (addx x) 0 := (contDiff_const.add contDiff_id).contDiffAt
    have raw : ContMDiffAt I₄ STModel ∞ F (addx x 0):=by simpa [addx] using ff x
    exact raw.comp 0 smooth.contMDiffAt
  have eqJ(x:↥V):mfderiv I₄ STModel (Kf x) 0=L x.val:=by
    have fd:MDifferentiableAt I₄ STModel F (addx x 0):=by
      simpa [addx] using (ff x).mdifferentiableAt (by simp)
    have tD:MDifferentiableAt I₄ I₄ (addx x) 0:=tr x |>.differentiableAt.mdifferentiableAt
    ext u
    have h:=mfderiv_comp_apply (I:=I₄) (I':=I₄) (I'':=STModel) 0 fd tD u
    change mfderiv I₄ STModel (Kf x) 0 u=L (addx x 0) ((mfderiv I₄ I₄ (addx x) 0) u) at h
    have a0:addx x 0=x.val:=add_zero x.val
    have dh:(show E→L[ℝ]E from mfderiv I₄ I₄ (addx x) 0)=ContinuousLinearMap.id ℝ E:=
      mfderiv_eq_fderiv.trans (tr x).fderiv
    have ee:(show E from (mfderiv I₄ I₄ (addx x) 0) u)=u:=congrArg (fun f:E→L[ℝ]E=>f u) dh
    have h1:=h.trans (congrArg (fun w:E=>L (addx x 0) w) ee)
    rw [a0] at h1
    exact h1
  have bi(x:↥V):Bijective (L x.val) := by
    have idr:(F:E→M) ∘ F.symm=ᶠ[𝓝 (F x.val)] id :=
      mem_of_superset (F.open_target.mem_nhds (co x)) (fun q hq=>F.right_inv hq)
    have e:(F.symm (F x.val))=x.val:=F.left_inv (vSub x.property)
    have h:MDifferentiableAt I₄ STModel F x.val:=(ff x).mdifferentiableAt (by simp)
    have j:MDifferentiableAt STModel I₄ F.symm (F x.val):=(fi x).mdifferentiableAt (by simp)
    have h':MDifferentiableAt I₄ STModel F (F.symm (F x.val)):=e.symm ▸ h
    have right: (L x.val).comp (L' (F x.val))=ContinuousLinearMap.id ℝ SpaceTimeModel := by
      have w:=mfderiv_comp (F x.val) h' j
      rw [idr.mfderiv_eq,mfderiv_id,e] at w
      exact w.symm
    have rr:RightInverse (L' (F x.val)) (L x.val):=fun u=>congrArg (fun f:SpaceTimeModel→L[ℝ]SpaceTimeModel=>f u) right
    have dim:Module.finrank ℝ E=Module.finrank ℝ SpaceTimeModel:=by
      simp [C30RTod5BalancedNormalCoord,SpaceTimeModel,Module.finrank_prod]
    have inj:Injective (L x.val):=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(L x.val).toLinearMap) dim).mpr rr.surjective
    exact ⟨inj,rr.surjective⟩
  obtain ⟨g,dir⟩:=c30rTod5_the_original_cone_rows_of_one_smooth_actual_spacetime_room_are_jointly_continuous_with_its_true_observer
    H F V vOpen p near fs
  have GC:Continuous (fun z:↥V×E=>H.g (Kf z.1 0)
      (mfderiv I₄ STModel (Kf z.1) 0 z.2) (mfderiv I₄ STModel (Kf z.1) 0 z.2)) := by
    refine g.congr ?_
    intro z
    rw [tp,eqJ]
    rfl
  have WC:Continuous (fun z:↥V×E=>H.g (Kf z.1 0)
      (mfderiv I₄ STModel (Kf z.1) 0 z.2) (H.timeDirection (Kf z.1 0))) := by
    refine dir.congr ?_
    intro z
    rw [tp,eqJ]
    rfl
  obtain ⟨U,uo,UK,b,bp,C,Cp,Hprice⟩:=
    c30rTod5_the_same_true_balanced_two_axis_reader_gives_actual_scalar_regularity_and_uniform_relative_clock_prices
      H K (isCompact_singleton) κ kp Kf A B t ρ GC WC (by
        intro x hx
        have zx:x=⟨x₀,xV⟩:=mem_singleton_iff.mp hx
        subst x
        dsimp only
        simp only [eqJ]
        let A₀ (q:M) : Prop :=
          let J' : E→L[ℝ]TVec q := L x₀
          let k':=J' (1,(0,0));let n':=J' (0,(1,0))
          H.g q k' k'=0 ∧ H.g q n' n'=0 ∧ 0<H.g q k' n' ∧
           FutureCausal H.g H.timeDirection q k' ∧ FutureCausal H.g H.timeDirection q (-n') ∧
           (∀v:ℝ×ℝ,H.g q (J' (0,(0,v))) k'=0 ∧ H.g q (J' (0,(0,v))) n'=0)
        have root : A₀ (F x₀):=axis
        have ax : A₀ (Kf ⟨x₀,xV⟩ 0):=(tp ⟨x₀,xV⟩).symm ▸ root
        exact ⟨(bi ⟨x₀,xV⟩).injective,ax⟩)
  obtain ⟨W,Wo,WU⟩:=isOpen_induced_iff.mp uo
  have W₀:x₀∈W:=by
    have h:((⟨x₀,xV⟩ : ↥V))∈U:=UK (mem_singleton _)
    rw [←WU] at h
    exact h
  refine ⟨W∩V,Wo.inter vOpen,⟨W₀,xV⟩,inter_subset_right,b,bp,C,Cp,?_⟩
  intro z zW r rp a b'
  let x:↥V:=⟨z,zW.2⟩
  have xU:x∈U:=by rw [←WU];exact zW.1
  have rootA:A (Kf x 0)=r:=by rw [tp];change (F.symm (F z)).1=r;rw [F.left_inv (vSub zW.2),a]
  have rootB:B (Kf x 0)=r:=by rw [tp];change (F.symm (F z)).2.1=r;rw [F.left_inv (vSub zW.2),b']
  have close:∀ᶠ u:E in 𝓝 0,addx x u∈F.source:=
    (tr x).continuousAt.eventually (F.open_source.mem_nhds (show addx x 0∈F.source by simpa [addx] using vSub zW.2))
  have eqA:(fun u:E=>da (addx x u))=ᶠ[𝓝 0]A∘Kf x:=by
    filter_upwards [close] with u hu
    change (addx x u).1=(F.symm (F (addx x u))).1
    rw [F.left_inv hu]
  have eqB:(fun u:E=>db (addx x u))=ᶠ[𝓝 0]B∘Kf x:=by
    filter_upwards [close] with u hu
    change (addx x u).2.1=(F.symm (F (addx x u))).2.1
    rw [F.left_inv hu]
  have Ad:HasFDerivAt (A∘Kf x) da 0:=by
    have h:=da.hasFDerivAt.comp 0 (tr x)
    rw [ContinuousLinearMap.comp_id] at h
    exact h.congr_of_eventuallyEq eqA.symm
  have Bd:HasFDerivAt (B∘Kf x) db 0:=by
    have h:=db.hasFDerivAt.comp 0 (tr x)
    rw [ContinuousLinearMap.comp_id] at h
    exact h.congr_of_eventuallyEq eqB.symm
  have As:ContMDiffAt STModel RModel ∞ A (F z):=da.contDiff.contDiffAt.comp_contMDiffAt (fi x)
  have Bs:ContMDiffAt STModel RModel ∞ B (F z):=db.contDiff.contDiffAt.comp_contMDiffAt (fi x)
  let Vpos : Set E:=V ∩ {q:E|0<q.1} ∩ {q:E|0<q.2.1}
  have op:IsOpen Vpos:=(vOpen.inter (isOpen_lt continuous_const continuous_fst)).inter
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
  have vz:F.symm (F z)∈Vpos:=by
    rw [F.left_inv (vSub zW.2)]
    exact ⟨⟨zW.2,(show 0<z.1 by rw [a]; exact rp)⟩,(show 0<z.2.1 by rw [b']; exact rp)⟩
  have nearZ:∀ᶠ q:M in 𝓝 (F z),q∈F.target ∧ F.symm q∈Vpos :=
    by filter_upwards [F.open_target.mem_nhds (co x),(fi x).continuousAt.eventually (op.mem_nhds vz)] with q h₀ h₁; exact ⟨h₀,h₁⟩
  have ta:t=ᶠ[𝓝 (F z)](fun q=>(Real.log (A q)-Real.log (B q))/(2*κ)):=by
    filter_upwards [nearZ] with q h
    have h' := (reads (F.symm q) h.2.1.1 h.2.1.2 h.2.2).1
    rw [F.right_inv h.1] at h'
    exact h'
  have ra:ρ=ᶠ[𝓝 (F z)](fun q=>Real.sqrt (A q*B q)):=by
    filter_upwards [nearZ] with q h
    have h' := (reads (F.symm q) h.2.1.1 h.2.1.2 h.2.2).2
    rw [F.right_inv h.1] at h'
    exact h'
  have Jbi:Bijective (mfderiv I₄ STModel (Kf x) 0):=by rw [eqJ];exact bi x
  have As' : ContMDiffAt STModel RModel ∞ A (Kf x 0):=by rw [tp];exact As
  have Bs' : ContMDiffAt STModel RModel ∞ B (Kf x 0):=by rw [tp];exact Bs
  have ta' : t=ᶠ[𝓝 (Kf x 0)](fun q=>(Real.log (A q)-Real.log (B q))/(2*κ)):=by rw [tp];exact ta
  have ra' : ρ=ᶠ[𝓝 (Kf x 0)](fun q=>Real.sqrt (A q*B q)):=by rw [tp];exact ra
  have Hs:=Hprice x xU r rp rootA rootB Ad Bd (sf x) Jbi As' Bs' ta' ra'
  have ts:ContMDiffAt STModel RModel ∞ t (F z):=by simpa only [tp] using Hs.1
  have ls:ContMDiffAt STModel RModel ∞ (fun q:M=> -Real.log (ρ q)) (F z):=by simpa only [tp] using Hs.2.1
  exact ⟨ts,ls,Kf x,tp x,(sf x).mdifferentiableAt (by simp),Jbi,Hs.2.2.1,Hs.2.2.2.1,Hs.2.2.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_bismooth_actual_normal_room_at_the_old_axis_origin_gives_the_true_clock_price_on_an_open_balanced_diagonal
