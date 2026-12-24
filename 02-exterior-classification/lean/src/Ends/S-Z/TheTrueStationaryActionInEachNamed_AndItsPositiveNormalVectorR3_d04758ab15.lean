import C30RSeatEndsTheVerySameNamedSignedArmOfTheMarkedOriginalComponentOwnsItsActualSmoothStationaryScaleAndAllItsPhysicalFlightsWithoutAnyFurtherCovarianceHypothesisR3
import C30RSeatEndsThePhysicalStationaryTranslationOfOneActualNormalFibreIsUnaffectedByChangingItsOriginalSourceAndReceivingLocalReadersR2
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "E₀" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E₀ M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Stronger than a family of unrelated fibre germs: all incident original
angular labels near the source and recipient are read in the SAME two
open writers, even if the global orbit rotates the receiving label. -/
def samePhysicalJointAngularBoostGerm {C M:Type*}[TopologicalSpace C](Φ:ℝ→M→M)(P:ℝ→C→C)(f:Ω×C→M)(s:ℝ)(y:C)(g:C→ℝ):Prop:=
  ∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→Φ s (f z)=f ((g z.2*z.1.1,z.1.2/g z.2),P s z.2)

theorem on_an_invariant_original_arm_the_full_stationary_motion_of_the_same_physical_normal_tube_is_a_joint_angular_and_positive_normal_germ
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×E₀))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(T a:ℝ)(hk:0<Real.log a/T)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K:Set ↥C)(D:↥C→Set ↥C)(write:↥C→Ω×↥C→M)
    (reg:ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up C inv T a B h K D write)
    (F:StationaryFlow ↥c.val)(fr:∀s y,(F.eval s y).val=P s y.val)
    (A:Set ↥c.val)(ao:IsOpen A)(co:IsOpen C)(fc:∀s,Continuous (F.eval s))(av:A⊆Subtype.val ⁻¹' C)(iv:∀s y,F.eval s y∈A↔y∈A)
    (f:Ω×↥c.val→M)
    (read:∀i:↥C,∀y:↥c.val,(hy:y∈A)→let a:↥C:=⟨y.val,av hy⟩;a∈D i→
      ∀ᶠ z:Ω×↥c.val in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z=write i (z.1,originalMaterialOpenLift Subtype.val C i z.2)):
    let κ:=Real.log a/T
    ∃w:↥c.val→ℝ,ContinuousOn w A ∧ (∀y,0<w y) ∧ ∀s y,y∈A→samePhysicalJointAngularBoostGerm H.flow.eval F.eval f s y
      (fun z=>Real.exp (κ*s)*w z/w (F.eval s z)):=by
  classical
  intro κ
  let χ:=fun (s:ℝ)(y:C)=>(⟨P (orientedStationaryTime up s) y.val,inv _ _ y.property⟩:C)
  obtain ⟨v,vc,vp,law⟩:=on_the_same_selected_named_arm_of_the_original_partly_missing_section_the_full_stationary_normal_action_and_positive_reciprocal_normal_gain_come_from_the_very_same_actual_time_flow R P k U b up C inv T a hk B h K D write reg
  have center(i:C):i∈D i:=by
    obtain ⟨ch,man,_,_,_,_,_,_,_,_,_,_,views,_⟩:=reg
    letI :ChartedSpace Ω C:=ch
    letI :IsManifold 𝓘(ℝ,Ω) ∞ C:=man
    obtain ⟨d,l,v,_,_,_,_,_,_,m,_,ctr,_⟩:=views
    rw [←m]
    exact (ctr i).2
  let w:=fun y:↥c.val=>if hy:y.val∈C then v ⟨y.val,hy⟩ else 1
  have wp(y:↥c.val):0<w y:=by dsimp only [w];split <;> first | exact vp _ | exact zero_lt_one
  have cw:ContinuousOn w A:=by
    apply continuousOn_iff_continuous_restrict.mpr
    let lift:↥A→C:=fun y=>⟨y.val.val,av y.property⟩
    have lc:Continuous lift:=Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have e:A.restrict w=v ∘ lift:=by funext y;exact dif_pos (av y.property)
    change Continuous (A.restrict w)
    rw [e];exact vc.comp lc
  refine ⟨w,cw,wp,?_⟩
  intro s y hy
  let t:=orientedStationaryTime up s
  let i:C:=⟨y.val,av hy⟩
  have hj:F.eval s y∈A:=(iv s y).mpr hy
  let j:C:=⟨(F.eval s y).val,av hj⟩
  have twice:orientedStationaryTime up t=s:=by cases up <;> simp [t,orientedStationaryTime]
  have chi:χ t i=j:=Subtype.ext ((congrArg (fun l=>P l y.val) twice).trans (fr s y).symm)
  have rate:(if up then Real.exp (κ*t) else (Real.exp (κ*t))⁻¹)=Real.exp (κ*s):=by
    cases up <;> simp [t,orientedStationaryTime,mul_neg,Real.exp_neg]
  let g:=fun z:↥c.val=>Real.exp (κ*s)*w z/w (F.eval s z)
  have cp(z:↥c.val)(za:z∈A):ContinuousAt w z:=(cw z za).continuousAt (ao.mem_nhds za)
  have gc:ContinuousAt g y:=(continuousAt_const.mul (cp y hy)).div ((cp _ hj).comp (f:=F.eval s) (fc s).continuousAt) (wp _).ne'
  have gp(z:↥c.val):0<g z:=div_pos (mul_pos (Real.exp_pos _) (wp _)) (wp _)
  let χsrc:=originalMaterialOpenLift (C:=↥c.val) Subtype.val C i
  let χrec:=originalMaterialOpenLift (C:=↥c.val) Subtype.val C j
  have src:Tendsto χsrc (𝓝 y) (𝓝 i):=originalMaterialOpenLift_tendsto Subtype.val continuous_subtype_val C co i y (av hy)
  let FF:=fun z:Ω×↥c.val=>((g z.2*z.1.1,z.1.2/g z.2),F.eval s z.2)
  have fc':ContinuousAt FF (0,y):=by
    have cc:ContinuousAt (fun z:Ω×↥c.val=>g z.2) (0,y):=gc.tendsto.comp (continuous_snd.tendsto ((0:Ω),y))
    exact ((cc.mul (continuousAt_fst.comp (f:=Prod.fst) continuousAt_fst)).prodMk ((continuousAt_snd.comp (f:=Prod.fst) continuousAt_fst).div cc (gp y).ne')).prodMk ((fc s).continuousAt.comp (f:=Prod.snd) continuousAt_snd)
  have f0:FF (0,y)=(0,F.eval s y):=by simp [FF]
  have ft:Tendsto FF (𝓝 (0,y)) (𝓝 (0,F.eval s y)):=f0 ▸ fc'.tendsto
  let SS:=fun z:Ω×↥c.val=>(z.1,χsrc z.2)
  have st:Tendsto SS (𝓝 (0,y)) (𝓝 (0,i)):=(continuous_fst.tendsto ((0:Ω),y)).prodMk_nhds (src.comp (continuous_snd.tendsto ((0:Ω),y)))
  have aj:χ t i∈D j:=chi.symm ▸ center j
  have law':=st.eventually (law t i j i (center i) aj)
  have openSide:∀ᶠ z:Ω×↥c.val in 𝓝 (0,y),z.2∈A:=continuous_snd.continuousAt.eventually (ao.mem_nhds hy)
  filter_upwards [law',read i y hy (center i),ft.eventually (read j _ hj (center j)),openSide] with z ht fst snd za
  intro r₁ r₂
  have yV:=av za
  have yA: F.eval s z.2∈A:=(iv s z.2).mpr za
  have pV:=av yA
  let u:C:=⟨z.2.val,yV⟩
  let u':C:=⟨(F.eval s z.2).val,pV⟩
  have us:χsrc z.2=u:=originalMaterialOpenLift_val _ C i _ yV
  have ur:χrec (F.eval s z.2)=u':=originalMaterialOpenLift_val _ C j _ pV
  have mov:χ t u=u':=Subtype.ext ((congrArg (fun l=>P l z.2.val) twice).trans (fr s z.2).symm)
  have wi:w z.2=v u:=by dsimp only [w];rw [dif_pos (show z.2.val∈C from yV)]
  have wj:w (F.eval s z.2)=v u':=by dsimp only [w];rw [dif_pos (show (F.eval s z.2).val∈C from pV)]
  have mt:=ht r₁ r₂
  change H.flow.eval (orientedStationaryTime up t) (write i (z.1,χsrc z.2))=write j
    ((((if up then Real.exp (κ*t) else (Real.exp (κ*t))⁻¹)*v (χsrc z.2)/v (χ t (χsrc z.2)))*z.1.1,
      z.1.2/((if up then Real.exp (κ*t) else (Real.exp (κ*t))⁻¹)*v (χsrc z.2)/v (χ t (χsrc z.2)))),χ t (χsrc z.2)) at mt
  rw [twice,us,mov,rate] at mt
  have eqg:g z.2=Real.exp (κ*s)*v u/v u':=by dsimp only [g];rw [wi,wj]
  have sp:=fst r₁ r₂
  have rp:=snd (mul_pos (gp _) r₁) (div_pos r₂ (gp _))
  change f z=write i (z.1,χsrc z.2) at sp
  change f (FF z)=write j ((g z.2*z.1.1,z.1.2/g z.2),χrec (F.eval s z.2)) at rp
  change H.flow.eval s (f z)=f (FF z)
  rw [sp,us,rp,ur,eqg]
  exact mt
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.on_an_invariant_original_arm_the_full_stationary_motion_of_the_same_physical_normal_tube_is_a_joint_angular_and_positive_normal_germ
