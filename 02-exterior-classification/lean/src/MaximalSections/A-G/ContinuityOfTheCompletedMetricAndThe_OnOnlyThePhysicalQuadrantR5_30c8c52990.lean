import C30RTod5ACompletedMissingCornerPaysTheTruePhysicalPositiveConeWithoutAddingItsZeroVertexToSpacetimeR6
import C30RTod5TheSameTruePositiveRadiusTimeWriterConfersSmoothnessOnItsLiteralPhysicalScalars
import C30RTod5TheLiteralPositiveNormalCoordinatesPayTheExactTwoLogJetsAndTheTrueBalancedTimeColumnR4

namespace EMClassification.Tod4
open Set Filter Function Metric Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => C30RTod5BalancedNormalCoord
local notation "I₄" => 𝓘(ℝ,E)

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem c30rTod5_an_actual_positive_local_inverse_has_bijective_physical_derivative
    (F:E→M) (x:E) (K:OpenPartialHomeomorph E M) (xK:x∈K.source)
    (eq:F=ᶠ[𝓝 x]K) (Fs:ContMDiffAt I₄ STModel ∞ F x)
    (Ism:ContMDiffAt STModel I₄ ∞ K.symm (F x)) :
    Bijective (mfderiv I₄ STModel F x) := by
  let p:=F x
  have pe:K x=p:=eq.self_of_nhds.symm
  have pt:p∈K.target:=pe ▸ K.map_source xK
  have bk:K.symm p=x:=pe ▸ K.left_inv xK
  let J:E→L[ℝ]SpaceTimeModel:=mfderiv I₄ STModel F x
  let L:SpaceTimeModel→L[ℝ]E:=mfderiv STModel I₄ K.symm p
  have fp:MDifferentiableAt I₄ STModel F x:=Fs.mdifferentiableAt (by simp)
  have ip:MDifferentiableAt STModel I₄ K.symm p:=Ism.mdifferentiableAt (by simp)
  have tn:Tendsto K.symm (𝓝 p) (𝓝 x):=bk ▸ Ism.continuousAt.tendsto
  have eqR:F∘K.symm=ᶠ[𝓝 p]id:=by
    filter_upwards [tn.eventually eq,K.open_target.mem_nhds pt] with z he hz
    exact he.trans (K.right_inv hz)
  have f₀:MDifferentiableAt I₄ STModel F (K.symm p):=bk.symm ▸ fp
  have b:J.comp L=ContinuousLinearMap.id ℝ SpaceTimeModel:=by
    have v:=mfderiv_comp p f₀ ip
    rw [eqR.mfderiv_eq,mfderiv_id,bk] at v
    exact v.symm
  have r:RightInverse L J:=fun v=>congrArg (fun A:SpaceTimeModel→L[ℝ]SpaceTimeModel=>A v) b
  have dim:Module.finrank ℝ E=Module.finrank ℝ SpaceTimeModel:=by
    simp [C30RTod5BalancedNormalCoord,SpaceTimeModel,Module.finrank_prod]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=J.toLinearMap) dim).mpr r.surjective,r.surjective⟩

/-- The completed metric is used solely as a continuous limiting quadratic
form at the missing vertex. The scalar derivatives, spacetime inverse,
and choice of future cone are all witnessed in the true original
exterior at positive radius. -/
theorem c30rTod5_a_completed_normal_corner_gives_a_true_balanced_clock_price_only_on_its_identical_positive_physical_wedge
    (H:ClassificationInput (M:=M) (S:=S))
    (F:E→M) (G:E→E→L[ℝ]E→L[ℝ]ℝ) (U:Set E) (Uo:IsOpen U)
    (y₀:ℝ×ℝ) (x₀U:((0,(0,y₀)):E)∈U) (t ρ:M→ℝ) (κ:ℝ) (kp:0<κ)
    (GC:Continuous (fun z:↥U×E=>G z.1.val z.2 z.2))
    (WC:Continuous (fun z:↥U×E=>G z.1.val z.2 (1,(-1,0))))
    (block:∃ν>0,∃γ:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ,(∀v,v≠0→0<γ v v)∧
      ∀u v:E,G (0,(0,y₀)) u v=ν*(u.1*v.2.1+u.2.1*v.1)+γ u.2.2 v.2.2)
    (phys:∀ x∈U,0<x.1→0<x.2.1→
      (∃K:OpenPartialHomeomorph E M,x∈K.source∧F=ᶠ[𝓝 x]K∧
        ContMDiffAt I₄ STModel ∞ F x ∧ ContMDiffAt STModel I₄ ∞ K.symm (F x)) ∧
      ∀u v:E,H.g (F x) (mfderiv I₄ STModel F x u) (mfderiv I₄ STModel F x v)=G x u v)
    (read:∀ x∈U,0<x.1→0<x.2.1→
      t (F x)=(Real.log x.1-Real.log x.2.1)/(2*κ)∧ρ (F x)=Real.sqrt (x.1*x.2.1))
    (fut:∀r>0,∀y:ℝ×ℝ,((r,(r,y)):E)∈U→
      let J:=fun s:ℝ=>F (r*Real.exp (κ*s),(r*Real.exp (-(κ*s)),y))
      FutureCausal H.g H.timeDirection (F (r,(r,y))) (velocity J 0)) :
    ∃ V:Set E,IsOpen V ∧ ((0,(0,y₀)):E)∈V ∧ V⊆U ∧∃b>0,∃C>0,
      ∀r>0,∀y:ℝ×ℝ,((r,(r,y)):E)∈V→C30RTod5ActualMixedDiagonalPrice H t ρ b C (F (r,(r,y))) := by
  classical
  let x₀:E:=(0,(0,y₀))
  let o:↥U:=⟨x₀,x₀U⟩
  let n:E:=(1,(-1,0))
  let addx (x:↥U)(u:E):E:=x.val+u
  let W (x:↥U)(u:E):M:=F (addx x u)
  obtain ⟨V,Vo,inV,b,bp,C,Cp,price⟩:=
    c30rTod5_a_true_completed_normal_block_and_positive_side_physical_orientation_pay_the_same_log_clock_on_a_missing_corner
      H ({o}:Set ↥U) isCompact_singleton (fun x=>G x.val) GC WC
       (fun x hx=>by obtain rfl:=mem_singleton_iff.mp hx;exact block) κ kp t ρ W
  have Gneg:G x₀ n n<0:=by
    obtain ⟨ν,νp,γ,_,bb⟩:=block
    rw [bb n n]
    change ν*(1*(-1)+(-1)*1)+γ 0 0<0
    simp only [map_zero,zero_apply]
    nlinarith
  have negC:Continuous (fun x:↥U=>G x.val n n):=GC.comp (continuous_id.prodMk continuous_const)
  obtain ⟨A,Ao,AV⟩:=isOpen_induced_iff.mp Vo
  obtain ⟨B,Bo,BN⟩:=isOpen_induced_iff.mp (isOpen_lt negC continuous_const)
  have A₀:x₀∈A:=by change o∈Subtype.val ⁻¹' A; rw [AV];exact inV (mem_singleton _)
  have B₀:x₀∈B:=by change o∈Subtype.val ⁻¹' B; rw [BN];exact Gneg
  let P:Set E:=(A∩B)∩U
  refine ⟨P,(Ao.inter Bo).inter Uo,⟨⟨A₀,B₀⟩,x₀U⟩,inter_subset_right,b,bp,C,Cp,?_⟩
  intro r rp y xP
  let z:E:=(r,(r,y))
  let x:↥U:=⟨z,xP.2⟩
  have xV:x∈V:=by rw [←AV];exact xP.1.1
  have neg:G z n n<0:=by
    have e:x∈Subtype.val ⁻¹' B:=xP.1.2
    rw [BN] at e
    exact e
  obtain ⟨⟨K,xK,eK,fs,is⟩,pull⟩:=phys z xP.2 rp rp
  let L:E→L[ℝ]SpaceTimeModel:=mfderiv I₄ STModel F z
  have add₀:addx x 0=z:=add_zero _
  have base:W x 0=F z:=congrArg F add₀
  have tr:HasFDerivAt (addx x) (ContinuousLinearMap.id ℝ E) 0:=(hasFDerivAt_id (0:E)).const_add z
  have q:ContMDiffAt I₄ I₄ ∞ (addx x) 0:=((contDiff_const.add contDiff_id).contDiffAt).contMDiffAt
  have sf:ContMDiffAt I₄ STModel ∞ (W x) 0:=(add₀.symm ▸ fs).comp 0 q
  let LW:E→L[ℝ]SpaceTimeModel:=mfderiv I₄ STModel (W x) 0
  let LF:E→E→L[ℝ]SpaceTimeModel:=fun v=>mfderiv I₄ STModel F v
  let LD:E→L[ℝ]E:=mfderiv I₄ I₄ (addx x) 0
  have der:LW=L:=by
    have ms:MDifferentiableAt I₄ STModel F (addx x 0):=add₀.symm ▸ (fs.mdifferentiableAt (by simp))
    have ch:=mfderiv_comp 0 ms (tr.differentiableAt.mdifferentiableAt : MDifferentiableAt I₄ I₄ (addx x) 0)
    have ev:LD=ContinuousLinearMap.id ℝ E:=mfderiv_eq_fderiv.trans tr.fderiv
    change LW=(LF (addx x 0)).comp LD at ch
    exact ch.trans (by rw [ev,ContinuousLinearMap.comp_id,add₀])
  have bij:Bijective LW:=by
    rw [der]
    exact c30rTod5_an_actual_positive_local_inverse_has_bijective_physical_derivative F z K xK eK fs is
  have fore:H.g (F z) (L n) (H.timeDirection (F z))<0:=by
    let J:ℝ→M:=fun s=>F (r*Real.exp (κ*s),(r*Real.exp (-(κ*s)),y))
    let v:SpaceTimeModel:=velocity J 0
    have vel:v=(κ*r) • L n:=
      c30rTod5_the_actual_positive_balanced_log_velocity_is_its_four_dimensional_normal_difference
        F r κ y (fs.mdifferentiableAt (by simp)) J EventuallyEq.rfl
    have a:H.g (F z) v (H.timeDirection (F z))<0:=(fut r rp y xP.2).2
    rw [vel,map_smul,smul_apply,smul_eq_mul] at a
    exact neg_of_mul_neg_right a (mul_pos kp rp).le
  let vT:E→ℝ:=fun z=>(Real.log z.1-Real.log z.2.1)/(2*κ)
  let vL:E→ℝ:=fun z=>-(Real.log z.1+Real.log z.2.1)/2
  have za:ContDiffAt ℝ ∞ (fun x:E=>Real.log x.1) z:=
    ((contDiff_fst:ContDiff ℝ ∞ (fun x:E=>x.1)).contDiffAt).log (show z.1≠0 from rp.ne')
  have zb:ContDiffAt ℝ ∞ (fun x:E=>Real.log x.2.1) z:=
    ((contDiff_fst.comp contDiff_snd:ContDiff ℝ ∞ (fun x:E=>x.2.1)).contDiffAt).log (show z.2.1≠0 from rp.ne')
  have zt:ContDiffAt ℝ ∞ vT z:=(za.sub zb).div_const _
  have zl:ContDiffAt ℝ ∞ vL z:=((za.add zb).neg).div_const _
  have near:∀ᶠ p:E in 𝓝 z,p∈U∧0<p.1∧0<p.2.1:=by
    filter_upwards [Uo.mem_nhds xP.2,continuous_fst.continuousAt.eventually (Ioi_mem_nhds rp),
      (continuous_fst.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds rp)] with v h a d
    exact ⟨h,a,d⟩
  let ℓ:=fun q:M=> -Real.log (ρ q)
  have rt:t∘F=ᶠ[𝓝 z]vT:=near.mono (fun _ h=>(read _ h.1 h.2.1 h.2.2).1)
  have rl:ℓ∘F=ᶠ[𝓝 z]vL:=by
    filter_upwards [near] with q h
    change -Real.log (ρ (F q))=_
    rw [(read q h.1 h.2.1 h.2.2).2,Real.log_sqrt (mul_pos h.2.1 h.2.2).le,
      Real.log_mul h.2.1.ne' h.2.2.ne']
    dsimp [vL]
    ring
  have ts:=c30rTod5_the_original_open_physical_inverse_transfers_each_of_its_exact_material_scalar_germs
    I₄ STModel F z K xK eK is vT zt.contMDiffAt t rt
  have ls:=c30rTod5_the_original_open_physical_inverse_transfers_each_of_its_exact_material_scalar_germs
    I₄ STModel F z K xK eK is vL zl.contMDiffAt ℓ rl
  have move:Tendsto (addx x) (𝓝 0) (𝓝 z):=add₀ ▸ tr.continuousAt.tendsto
  have tG:(t∘W x)=ᶠ[𝓝 (0:E)](fun v=>(Real.log (r+v.1)-Real.log (r+v.2.1))/(2*κ)):=
    rt.comp_tendsto move
  have rr:ρ∘F=ᶠ[𝓝 z](fun u:E=>Real.sqrt (u.1*u.2.1)):=near.mono (fun _ h=>(read _ h.1 h.2.1 h.2.2).2)
  have rG:ρ∘W x=ᶠ[𝓝 (0:E)](fun v=>Real.sqrt ((r+v.1)*(r+v.2.1))):=rr.comp_tendsto move
  have log:=c30rTod5_the_actual_two_normal_logarithms_have_the_same_exact_rescaled_jets
    (W x) t ρ r κ rp tG rG
  have point:=price x xV r rp
  have pullW:∀u v:E,H.g (W x 0) (LW u) (LW v)=G z u v:=by
    intro u v
    rw [base,der]
    exact pull u v
  have timeW:H.g (W x 0) (LW n) (H.timeDirection (W x 0))<0:=by
    rw [base,der]
    exact fore
  have sqW:H.g (W x 0) (LW n) (LW n)<0:=(pullW n n).trans_lt neg
  have out:=point pullW sqW timeW (base.symm ▸ ts) (base.symm ▸ ls)
    (sf.mdifferentiableAt (by simp)) bij log.1 log.2
  exact base ▸ out

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_completed_normal_corner_gives_a_true_balanced_clock_price_only_on_its_identical_positive_physical_wedge
