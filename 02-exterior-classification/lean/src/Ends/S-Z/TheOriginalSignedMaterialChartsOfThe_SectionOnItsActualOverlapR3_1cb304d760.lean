import C30RSeatEndsTheSingleSignedPhysicalCornerChartOfOneCompletedArmReadsEveryNearbyActuallyAttainedMarkOnItsWholeOldAngularZeroSection
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M][T2Space M]
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
local notation "𝕍" => (ℝ×(ℝ×(ℝ×ℝ)))
local notation "Ω" => (ℝ×ℝ)
/-- Both the angular coordinates and their true inverse come from one and
the same physical signed chart. In particular they recover the whole germ of
the actual original material mark, not just its value at the chosen centre. -/
theorem a_registered_completed_two_axis_chart_has_its_actual_smooth_angular_writer_and_ambient_reader_for_the_same_whole_germ_of_original_corner_points
    (J:ℝ→ℝ×C→M)(κ:ℝ)(U:Set C)(q:U→M)
    (each:∀u:U,ActualPhysicalOverlapOfTheSameCompletedWedge J κ u.val (q u))
    (y:U)(j:𝕍→M)(own:ActualPhysicalOverlapWrittenBy J κ y.val (q y) j):
    let c:=chartAt Ω y.val;let b:=c y.val;let p:=q y
    let W:=fun z:Ω=>j (0,0,z)
    ∃read:M→Ω,W b=p ∧ ContMDiffAt 𝓘(ℝ,Ω) STModel ∞ W b ∧ ContMDiffAt STModel 𝓘(ℝ,Ω) ∞ read p ∧
      (∀ᶠ z in 𝓝 b,read (W z)=z) ∧
      ∀ᶠ u:U in 𝓝 y,W (c u.val)=q u ∧ read (q u)=c u.val:=by
  classical
  intro c b p W
  have material:=the_same_signed_completion_at_one_attained_label_reads_every_nearby_physical_zero_of_the_very_same_material_arm_on_its_angular_zero_section J κ U q each y j own
  obtain ⟨j0,⟨O,_,pin,reg,_⟩,I,isrc,idst,forward,_,invs,lr,_⟩:=own
  let emb:Ω→𝕍:=fun z=>(0,0,z)
  let last:𝕍→Ω:=fun z=>z.2.2
  let e:=extChartAt STModel p
  let read:=fun u:M=>last (I.symm (e u))
  have es:ContDiff ℝ ∞ emb:=by dsimp [emb];fun_prop
  have ls:ContDiff ℝ ∞ last:=by dsimp [last];fun_prop
  have ws:ContMDiffAt 𝓘(ℝ,Ω) STModel ∞ W b:=
    ((reg (emb b) pin).2).comp b (contMDiffAt_iff_contDiffAt.mpr es.contDiffAt)
  have smInv:ContMDiffAt 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,𝕍) ∞ I.symm (e p):=contMDiffAt_iff_contDiffAt.mpr invs
  have se:ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ e p:=contMDiffAt_extChartAt' (mem_chart_source _ _)
  have lr₁:∀ᶠ z:Ω in 𝓝 b,I.symm (e (j (emb z)))=emb z:=es.continuous.continuousAt.tendsto.eventually lr
  have left:∀ᶠ z:Ω in 𝓝 b,read (W z)=z:=lr₁.mono (fun z h=>congrArg last h)
  have cz:ContinuousAt (fun u:U=>c u.val) y:=(c.continuousAt (mem_chart_source _ _)).comp continuous_subtype_val.continuousAt
  have sl:ContMDiffAt 𝓘(ℝ,𝕍) 𝓘(ℝ,Ω) ∞ last (I.symm (e p)):=contMDiffAt_iff_contDiffAt.mpr ls.contDiffAt
  have ee:ContMDiffAt STModel 𝓘(ℝ,𝕍) ∞ ((I.symm:SpaceTimeModel→𝕍) ∘ (e:M→SpaceTimeModel)) p:=smInv.comp p se
  have raw:ContMDiffAt STModel 𝓘(ℝ,Ω) ∞ (last ∘ ((I.symm:SpaceTimeModel→𝕍) ∘ (e:M→SpaceTimeModel))) p:=
    ContMDiffAt.comp (g:=last) (f:=((I.symm:SpaceTimeModel→𝕍) ∘ (e:M→SpaceTimeModel))) p sl ee
  have rsm:ContMDiffAt STModel 𝓘(ℝ,Ω) ∞ read p:=raw
  refine ⟨read,j0,ws,rsm,left,?_⟩
  filter_upwards [material,cz.tendsto.eventually left] with u z h
  exact ⟨z,(congrArg read z).symm.trans h⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_registered_completed_two_axis_chart_has_its_actual_smooth_angular_writer_and_ambient_reader_for_the_same_whole_germ_of_original_corner_points
