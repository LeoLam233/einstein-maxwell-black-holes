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

theorem the_final_measured_reciprocal_gauge_of_this_actual_named_missing_arm_reads_its_chosen_physical_tube_on_the_whole_positive_germ_of_its_own_original_angle
 (H:ClassificationInput (M:=M) (S:=S))
 (G:Ω×C→M)
 (J:ℝ→ℝ×A→M)(κ T:ℝ)
 (i:A)(D:ActualNativeGaussianFermiWriter H J κ T i)(up:Bool)
 (ν:A→C)(emb:IsOpenEmbedding ν)(ns:ContMDiff I₂ I₂ ∞ ν)
 (v:A→ℝ)(vs:ContMDiff I₂ RModel ∞ v)(vp:∀y,0<v y)
 (w:C→ℝ)(ws:ContMDiff I₂ RModel ∞ w)
 (write:Ω×A→M)
 (exactWrite:∀z,write z=actualArmSpacetimeRead J κ i (D.e (nativeArmNormalCoord i (actualOrientedArmNormalPair up v z))))
 (same:∀ᶠ z:Ω×A in 𝓝 (0,i),0<z.1.1→0<z.1.2→
   G (z.1,ν z.2)=write (trueNormalFibreMove (Real.exp (-w (ν z.2))) z.1,z.2))
:
 let e:=chartAt Ω i;let L:Ω→C:=fun y=>ν (e.symm y)
 let a:Ω→ℝ:=fun y=>v (e.symm y)*Real.exp (-w (L y))
 let X:=actualArmSpacetimeRead J κ i ∘ D.e ∘ c30rTod5ReciprocalFermiCoordinate up a
 ContDiffOn ℝ ∞ a e.target ∧ (∀y∈e.target,0<a y) ∧
 ∀ᶠ z:E in 𝓝 (0,(0,e i)),0<z.1→0<z.2.1→X z=G ((z.1,z.2.1),L z.2.2):=by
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
  exact ⟨As,Ap,ex⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_final_measured_reciprocal_gauge_of_this_actual_named_missing_arm_reads_its_chosen_physical_tube_on_the_whole_positive_germ_of_its_own_original_angle
