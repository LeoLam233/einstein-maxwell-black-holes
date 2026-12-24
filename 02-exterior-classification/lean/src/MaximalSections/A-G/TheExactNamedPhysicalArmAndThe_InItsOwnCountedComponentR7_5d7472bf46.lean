import C30RTod5TheSameReciprocalFermiCenterHasTheTrueCompletedScreenAndItsOriginalPhysicalPositiveInverse
import C30RTod5ACompletedNativeAngularGermWithTheSameOriginalPositiveReadPaysOneOpenRelativeClockBandR2
import C30RTod5LiteralPositiveGermsCarryTheSameActualMixedClockAndPhysicalFutureVelocityIntoEachNamedAngularCoordinate
import C30RSeatEndsTheActuallyRegisteredOrdinaryArmInTheMeasuredOriginalCountingBodyHasTheTrueFourDimensionalInverseInItsOwnTwoNormalVariablesAndTheSameMeasuredAngleR3

namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology WedgeEdge ClassificationInput Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => C30RTod5BalancedNormalCoord
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S C A:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
 [TopologicalSpace C][ChartedSpace Ω C][TopologicalSpace A][ChartedSpace Ω A][IsManifold I₂ ∞ A]

/-- Use the named arm's original four-dimensional Fermi chart, reached
by its own smooth measured angular change. The completed angle exists
only as a chart coordinate. The estimate is for the same positive
physical spacetime events of the whole counted reference. -/
theorem c30rTod5_an_original_named_arm_pays_the_clock_aperture_on_the_genuine_open_measured_angle_of_the_same_partly_missing_tube
 (H:ClassificationInput (M:=M) (S:=S))
 (G:Ω×C→M) (W:ℝ→ℝ→C→M) (P:StationaryFlow C)
 (J:ℝ→ℝ×A→M)(κ T d η δ:ℝ) (kp:0<κ) (dp:0<d) (ep:0<η) (δp:0<δ)
 (i:A)(D:ActualNativeGaussianFermiWriter H J κ T i)(up:Bool)
 (ν:A→C)(emb:IsOpenEmbedding ν)(ns:ContMDiff I₂ I₂ ∞ ν)
 (v:A→ℝ)(vs:ContMDiff I₂ RModel ∞ v)(vp:∀y,0<v y)
 (w:C→ℝ)(ws:ContMDiff I₂ RModel ∞ w)
 (write:Ω×A→M)
 (exactWrite:∀z,write z=actualArmSpacetimeRead J κ i (D.e (nativeArmNormalCoord i (actualOrientedArmNormalPair up v z))))
 (same:∀ᶠ z:Ω×A in 𝓝 (0,i),0<z.1.1→0<z.1.2→
   G (z.1,ν z.2)=write (trueNormalFibreMove (Real.exp (-w (ν z.2))) z.1,z.2))
 (t ρ:M→ℝ)
 (inSquare:∀a b:ℝ,(a,b)∈truePositiveNormalSquare d→∀y,W a b y=G ((a,b),y))
 (read:∀a b:ℝ,0<a→0<b→Real.sqrt (a*b)<η→∀y,
   W a b y∈H.outside∧ρ (W a b y)=Real.sqrt (a*b)∧t (W a b y)=(Real.log a-Real.log b)/(2*κ))
 (flow:∀r>0,∀s y,W (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y=
   H.flow.eval s (G ((r,r),P.eval (-s) y)))
 (future:∀r∈Ioo (0:ℝ) δ,∀y,FutureCausal H.g H.timeDirection
   (H.flow.eval 0 (G ((r,r),P.eval (-0) y)))
   (velocity (fun s:ℝ=>H.flow.eval s (G ((r,r),P.eval (-s) y))) 0)) :
    ∃ O:Set C,IsOpen O∧ν i∈O∧∃ r₀>0,∃ b>0,∃ K>0,
      ∀y∈O,∀r∈Ioo (0:ℝ) r₀,C30RTod5ActualMixedDiagonalPrice H t ρ b K (G ((r,r),y)) := by
  classical
  let e:=chartAt Ω i
  let y₀:=e i
  let x₀:E:=(0,(0,y₀))
  have isrc:i∈e.source:=mem_chart_source _ _
  have yT:y₀∈e.target:=e.map_source isrc
  have e₀:e.symm y₀=i:=e.left_inv isrc
  let L:Ω→C:=fun n=>ν (e.symm n)
  let a:Ω→ℝ:=fun n=>v (e.symm n)*Real.exp (-w (L n))
  have As:ContDiffOn ℝ ∞ a e.target:=by
    intro y hy
    have old:ContMDiffAt I₂ I₂ ∞ e.symm y:=
      (contMDiffOn_chart_symm (I:=I₂) (x:=i)).contMDiffAt (e.open_target.mem_nhds hy)
    have fs:ContDiffAt ℝ ∞ (fun u:Ω=>v (e.symm u)) y:=((vs (e.symm y)).comp y old).contDiffAt
    have ws':ContDiffAt ℝ ∞ (fun u:Ω=>w (L u)) y:=
      (((ws (L y)).comp (e.symm y) (ns (e.symm y))).comp y old).contDiffAt
    exact (fs.mul ws'.neg.exp).contDiffWithinAt
  have Ap:∀y∈e.target,0<a y:=fun y _=>mul_pos (vp (e.symm y)) (Real.exp_pos _)
  let Z:=c30rTod5ReciprocalFermiCoordinate up a
  let X:=actualArmSpacetimeRead J κ i ∘ D.e ∘ Z
  let arm:E→Ω×A:=fun p=>((p.1,p.2.1),e.symm p.2.2)
  have pC:Continuous (fun z:E=>z.2.2):=continuous_snd.comp continuous_snd
  have pAt:ContinuousAt (fun z:E=>z.2.2) x₀:=pC.continuousAt
  have eAt:ContinuousAt (fun y:Ω=>e.symm y) (x₀.2.2):=e.symm.continuousAt yT
  have ea:ContinuousAt (fun z:E=>e.symm z.2.2) x₀:=
    ContinuousAt.comp (f:=fun z:E=>z.2.2) (g:=fun y:Ω=>e.symm y) eAt pAt
  have armC:ContinuousAt arm x₀:=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt).prodMk ea
  have ar0:arm x₀=(0,i):=Prod.ext rfl e₀
  have go:Tendsto arm (𝓝 x₀) (𝓝 (0,i)):=by
    have x:=armC.tendsto
    rw [ar0] at x
    exact x
  obtain ⟨_,slots⟩:=c30rTod5_the_two_named_original_signed_normal_coordinates_keep_their_literal_positive_germ_and_smooth_reciprocal_gauge up a e.target e.open_target As Ap
  have fit(z:E)(hz:z.2.2∈e.target):
      Z z=nativeArmNormalCoord i (actualOrientedArmNormalPair up v
        (trueNormalFibreMove (Real.exp (-w (L z.2.2))) (z.1,z.2.1),e.symm z.2.2)) := by
    let q:=actualOrientedArmNormalPair up v
        (trueNormalFibreMove (Real.exp (-w (L z.2.2))) (z.1,z.2.1),e.symm z.2.2)
    obtain ⟨b₀,b₁,bY⟩:=nativeArmNormalCoord_values i q
    obtain ⟨a₀,a₁,aY⟩:=slots z
    have bY':((nativeArmNormalCoord i q) 2,(nativeArmNormalCoord i q) 3)=z.2.2:=bY.trans (e.right_inv hz)
    have scalars:
      q.1.1=(if up then z.1*a z.2.2 else z.2.1*(a z.2.2)⁻¹) ∧
      q.1.2=(if up then z.2.1*(a z.2.2)⁻¹ else z.1*a z.2.2):=by
      let v₀:=v (e.symm z.2.2)
      let g₀:=Real.exp (-w (L z.2.2))
      have av:a z.2.2=v₀*g₀:=rfl
      have vp₀:0<v₀:=vp (e.symm z.2.2)
      have gp₀:0<g₀:=Real.exp_pos _
      have invg:(v₀*g₀)⁻¹=g₀⁻¹*v₀⁻¹:=by
        field_simp [vp₀.ne',gp₀.ne']
      cases up
      · change z.2.1/g₀*v₀⁻¹=z.2.1*(a z.2.2)⁻¹ ∧ g₀*z.1*v₀=z.1*a z.2.2
        rw [av,invg]
        constructor <;> (try simp only [div_eq_mul_inv]) <;> ring
      · change g₀*z.1*v₀=z.1*a z.2.2 ∧ z.2.1/g₀*v₀⁻¹=z.2.1*(a z.2.2)⁻¹
        rw [av,invg]
        constructor <;> (try simp only [div_eq_mul_inv]) <;> ring
    apply PiLp.ext
    intro j
    fin_cases j
    · exact a₀.trans (b₀.trans scalars.1).symm
    · exact a₁.trans (b₁.trans scalars.2).symm
    · exact (congrArg Prod.fst aY).trans (congrArg Prod.fst bY').symm
    · exact (congrArg Prod.snd aY).trans (congrArg Prod.snd bY').symm
  have tgt:∀ᶠ z:E in 𝓝 x₀,z.2.2∈e.target:=pC.continuousAt.eventually (e.open_target.mem_nhds yT)
  have ex:∀ᶠ z:E in 𝓝 x₀,0<z.1→0<z.2.1→X z=G ((z.1,z.2.1),L z.2.2):=by
    filter_upwards [go.eventually same,tgt] with z orig hz ba bb
    have s:=orig ba bb
    change G ((z.1,z.2.1),L z.2.2)=write
       (trueNormalFibreMove (Real.exp (-w (L z.2.2))) (z.1,z.2.1),e.symm z.2.2) at s
    rw [exactWrite] at s
    change actualArmSpacetimeRead J κ i (D.e (Z z))=_
    rw [fit z hz]
    exact s.symm
  obtain ⟨reads,fut⟩:=
    c30rTod5_the_actual_positive_germ_of_a_named_arm_inherits_both_original_clock_reads_and_the_future_velocity_of_the_same_stationary_flight
       H G W P X L y₀ t ρ κ d η δ dp ep δp ex inSquare read flow future
  have ctr:nativeArmOriginalCenter i=c30rTod5LiftArmScreen y₀:=rfl
  obtain ⟨V,g,Vo,xV,g0,gT,zero,orig⟩:=
    c30rTod5_the_exact_native_reciprocal_fermi_angle_gauge_has_its_own_continuous_completed_pairing_strict_screen_and_original_positive_spacetime_inverse
      H J κ T i D up a e.target e.open_target As Ap y₀ yT ctr
  obtain ⟨U,Uo,yU,ε,εp,b,bp,K,Kp,prices⟩:=
    c30rTod5_one_true_positive_clock_germ_in_its_completed_coordination_has_one_open_signed_angle_and_positive_diagonal_price
      H X g V Vo y₀ xV t ρ κ kp g0 gT zero orig reads fut
  let dia:ℝ×Ω→E:=fun z=>(z.1,(z.1,z.2))
  have cd:Continuous dia:=continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)
  have td:Tendsto dia (𝓝 (0,y₀)) (𝓝 x₀):=cd.tendsto (0,y₀)
  obtain ⟨R,O,Ro,r0,Oo,o0,inc⟩:=mem_nhds_prod_iff'.mp (td.eventually ex)
  obtain ⟨r,rp,br⟩:=Metric.mem_nhds_iff.mp (Ro.mem_nhds r0)
  let room:=e.source ∩ e ⁻¹' (U∩O)
  have roomOpen:IsOpen room:=e.continuousOn.isOpen_inter_preimage e.open_source (Uo.inter Oo)
  refine ⟨ν '' room,emb.isOpenMap _ roomOpen,⟨i,⟨isrc,yU,o0⟩,rfl⟩,
    min r ε,lt_min rp εp,b,bp,K,Kp,?_⟩
  rintro y ⟨z,zroom,rfl⟩ u ur
  have rb:u∈Metric.ball (0:ℝ) r:=by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ur.1]
    exact (lt_min_iff.mp ur.2).1
  have fix:L (e z)=ν z:=congrArg ν (e.left_inv zroom.1)
  have old:=inc (show (u,e z)∈R×ˢO from ⟨br rb,zroom.2.2⟩) ur.1 ur.1
  change X (u,(u,e z))=G ((u,u),L (e z)) at old
  rw [fix] at old
  exact old ▸ prices (e z) zroom.2.1 u ⟨ur.1,(lt_min_iff.mp ur.2).2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_an_original_named_arm_pays_the_clock_aperture_on_the_genuine_open_measured_angle_of_the_same_partly_missing_tube
