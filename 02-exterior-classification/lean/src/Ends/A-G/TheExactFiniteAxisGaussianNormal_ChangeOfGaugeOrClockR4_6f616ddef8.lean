import C30RSeatEndsThePositiveGraphOfTheSameActualPeriodicallyTranslatedFiniteOrdinaryAxisHasItsLiteralBalancedMaterialRadiusAndPossiblyUnboundedTrueHeightAtTheUnchangedOriginalAngleR3
import C30RSeatEndsEveryTrueNamedOrdinaryArmOfTheSamePartlyMissingOriginalComponentOwnsItsWholeMaterialProductRadiusRootAndEverySuchCutEventIsTheTruePhysicalStationaryTranslateOfItsVerySameGluedNormalReaderR3
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge ClassificationInput
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
/-- The labels are read in the actual coordinate inverse and then in the
given inclusion. The only correction of the two normal components is
the explicit reciprocal normalization already chosen for these writers. -/
theorem the_signed_finite_normal_reader_of_a_named_gaussian_arm_is_the_single_balanced_material_reader_on_the_whole_component_with_the_same_angular_coordinate_inverse
    {H:ClassificationInput (M:=M) (S:=S)}(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(D:ActualNativeGaussianFermiWriter H J κ T i)
    {C₀:Type*}[TopologicalSpace C₀](ι:C→C₀)(ic:Continuous ι)(up:Bool)(v:C→ℝ)(vc:Continuous v)(vp:∀y,0<v y)
    (f:Ω×C₀→M)(price:C₀→ℝ)(pc:Continuous price)(pp:∀i,0<price i)(wrt:Ω×C→M)
    (registered:∀z,wrt z=actualArmSpacetimeRead J κ i (D.e (nativeArmNormalCoord i (actualOrientedArmNormalPair up v z))))
    (glued:∀ᶠ z:Ω×C in 𝓝 (0,i),0<z.1.1→0<z.1.2→f (z.1,ι z.2)=wrt z):
    let e:=chartAt Ω i;let u:=e i;let lbl:=fun w:Ω=>ι (e.symm w)
    let k:=fun w:Ω=>v (e.symm w)*price (lbl w)
    let G:=fun z:Ω×C₀=>f (trueNormalFibreMove (price z.2) z.1,z.2)
    (∀w,0<k w) ∧ (∀ᶠ w in 𝓝 u,ContinuousAt k w) ∧
    ∀ᶠ z:Ω×Ω in 𝓝 (0,u),0<z.1.1→0<z.1.2→
      actualArmSpacetimeRead J κ i (D.e (materialFiniteNormalPoint z.1.1 z.1.2 z.2))=
        G (materialAxisReadIntoTheBalancedPair up (k z.2) z.1,lbl z.2):=by
  intro e u lbl k G
  have es:i∈e.source:=mem_chart_source Ω i
  have tar:u∈e.target:=e.map_source es
  have back:e.symm u=i:=e.left_inv es
  have good(w:Ω):0<k w:=mul_pos (vp _) (pp _)
  have lC(w:Ω)(wT:w∈e.target):ContinuousAt lbl w:=ic.continuousAt.comp (f:=e.symm) (e.symm.continuousAt wT)
  have kc(w:Ω)(wT:w∈e.target):ContinuousAt k w:=(vc.continuousAt.comp (f:=e.symm) (e.symm.continuousAt wT)).mul (pc.continuousAt.comp (f:=lbl) (lC w wT))
  refine ⟨good,?_,?_⟩
  · filter_upwards [e.open_target.mem_nhds tar] with w wT;exact kc w wT
  let code:=fun z:Ω×Ω=>materialAxisReadIntoTheBalancedPair up (k z.2) z.1
  let p:=fun z:Ω×Ω=>price (lbl z.2)
  let src:=fun z:Ω×Ω=>(trueNormalFibreMove (p z) (code z),e.symm z.2)
  have first:ContinuousAt code (0,u):=by
    have c:ContinuousAt (fun z:Ω×Ω=>k z.2) (0,u):=(kc u tar).tendsto.comp (continuous_snd.tendsto ((0:Ω),u))
    cases up
    · exact ((continuous_snd.comp continuous_fst).continuousAt.div c (good u).ne').prodMk ((continuous_fst.comp continuous_fst).continuousAt.mul c)
    · exact ((continuous_fst.comp continuous_fst).continuousAt.div c (good u).ne').prodMk ((continuous_snd.comp continuous_fst).continuousAt.mul c)
  have pC:ContinuousAt p (0,u):=((pc.tendsto (lbl u)).comp (lC u tar).tendsto).comp (continuous_snd.tendsto ((0:Ω),u))
  have sC:ContinuousAt src (0,u):=((pC.mul first.fst).prodMk (first.snd.div pC (pp _).ne')).prodMk ((e.symm.continuousAt tar).comp (f:=Prod.snd) continuousAt_snd)
  have s0:src (0,u)=(0,i):=by cases up <;> simp [src,code,trueNormalFibreMove,materialAxisReadIntoTheBalancedPair,back]
  have st:Tendsto src (𝓝 (0,u)) (𝓝 (0,i)):=s0 ▸ sC.tendsto
  have atar:∀ᶠ z:Ω×Ω in 𝓝 (0,u),z.2∈e.target:=continuous_snd.continuousAt.eventually (e.open_target.mem_nhds tar)
  filter_upwards [st.eventually glued,atar] with z hit valid
  intro aa bb
  obtain ⟨nr,ns⟩:0<(code z).1∧0<(code z).2:=by
    cases up
    · exact ⟨div_pos bb (good _),mul_pos aa (good _)⟩
    · exact ⟨div_pos aa (good _),mul_pos bb (good _)⟩
  have wr:=hit (mul_pos (pp _) nr) (div_pos ns (pp _))
  have pair:actualOrientedArmNormalPair up v (src z)=(z.1,e.symm z.2):=by
    apply Prod.ext
    · apply Prod.ext
      · cases up <;> simp only [actualOrientedArmNormalPair,src,trueNormalFibreMove,p,code,materialAxisReadIntoTheBalancedPair,k,lbl,Bool.false_eq_true,if_false,if_true] <;> field_simp [(vp (e.symm z.2)).ne',(pp (ι (e.symm z.2))).ne'] <;> ring
      · cases up <;> simp only [actualOrientedArmNormalPair,src,trueNormalFibreMove,p,code,materialAxisReadIntoTheBalancedPair,k,lbl,Bool.false_eq_true,if_false,if_true] <;> field_simp [(vp (e.symm z.2)).ne',(pp (ι (e.symm z.2))).ne'] <;> ring
    · rfl
  have coords:nativeArmNormalCoord i (actualOrientedArmNormalPair up v (src z))=materialFiniteNormalPoint z.1.1 z.1.2 z.2:=by
    rw [pair]
    change z.1.1•eAxis 0+z.1.2•eAxis 1+(e (e.symm z.2)).1•eAxis 2+(e (e.symm z.2)).2•eAxis 3=_
    rw [e.right_inv valid];rfl
  rw [registered,coords] at wr
  exact wr.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_signed_finite_normal_reader_of_a_named_gaussian_arm_is_the_single_balanced_material_reader_on_the_whole_component_with_the_same_angular_coordinate_inverse
