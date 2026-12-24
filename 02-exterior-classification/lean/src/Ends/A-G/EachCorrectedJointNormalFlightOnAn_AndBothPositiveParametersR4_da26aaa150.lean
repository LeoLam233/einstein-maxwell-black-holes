import C30RSeatEndsTheSameGaussianArmReadsItsTwoNormalParametersAndEveryNearbyAngularLabelInBothOfItsActualChartDomainsIncludingAtTheCornerR3
import C30RSeatEndsOneFixedAngularWriterOnTheAttainedTransitionOfTheSameArmLaunchesEveryNearbyTwoParameterFlightWithTheLiteralOriginalCalibratedPhysicalVelocityR3
import C30RSeatEndsEveryNearbyEntireUnitNormalFlightOfTheChosenActualCompletedRoomRemainsInAnyOriginalOverlapAroundItsRestAndIsTransportedByItsGenuineLocalIsometryR3
open Set Filter Function Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge ClassificationInput GeodesicPath Tod4 Tod3.RestHarmonic
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => (ℝ×(ℝ×Ω))
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
def actualOrientedArmNormalPair (s:Bool)(v:C→ℝ)(z:Ω×C):Ω×C:=
  ((if s then z.1.1*v z.2 else z.1.2*(v z.2)⁻¹,if s then z.1.2*(v z.2)⁻¹ else z.1.1*v z.2),z.2)

theorem actualOrientedArmNormalPair_zero_and_continuity (s:Bool)(v:C→ℝ)(y:C)(reg:ContinuousAt v y)(pos:0<v y):
    actualOrientedArmNormalPair s v (0,y)=(0,y) ∧ ContinuousAt (actualOrientedArmNormalPair s v) (0,y):=by
  have c:ContinuousAt (fun z:Ω×C=>v z.2) (0,y):=reg.comp continuousAt_snd
  have d:ContinuousAt (fun z:Ω×C=>(v z.2)⁻¹) (0,y):=c.inv₀ pos.ne'
  constructor
  · cases s <;> simp [actualOrientedArmNormalPair]
  · cases s
    · exact ((continuousAt_fst.snd.mul d).prodMk (continuousAt_fst.fst.mul c)).prodMk continuousAt_snd
    · exact ((continuousAt_fst.fst.mul c).prodMk (continuousAt_fst.snd.mul d)).prodMk continuousAt_snd

theorem actualOrientedArmNormalPair_decomposition (s:Bool)(v:C→ℝ)(i:C)(z:Ω×C):
    let ξ:=nativeArmNormalCoord i (actualOrientedArmNormalPair s v z)
    let k:=(chartAt Ω i) z.2
    actualCornerFootPart ξ=k.1 • eAxis 2+k.2 • eAxis 3 ∧
      actualCornerTwoNormalPart ξ=z.1.1 • (v z.2 • (if s then eAxis 0 else eAxis 1))+z.1.2 • ((v z.2)⁻¹ • (if s then eAxis 1 else eAxis 0)) ∧
      (0<z.1.1→0<z.1.2→0<v z.2→0<ξ 0 ∧ 0<ξ 1):=by
  intro ξ k
  obtain ⟨a,b,_⟩:=nativeArmNormalCoord_values i (actualOrientedArmNormalPair s v z)
  have both:actualCornerTwoNormalPart ξ=(ξ 0) • eAxis 0+(ξ 1) • eAxis 1:=rfl
  refine ⟨?_,?_,?_⟩
  · change ξ-actualCornerTwoNormalPart ξ=_
    rw [both,a,b]
    simp only [ξ,nativeArmNormalCoord,actualOrientedArmNormalPair,k]
    abel
  · rw [both,a,b]
    cases s <;> simp [actualOrientedArmNormalPair,smul_smul,add_comm]
  · intro p q h
    rw [a,b]
    cases s <;> simp [actualOrientedArmNormalPair,mul_pos p h,mul_pos q (inv_pos.mpr h)]

/-- The IVP of the fixed incoming chart and the one witnessing its material
overlap need not be the same selected solution record. Original uniqueness
shows they are equal along the relevant interval on the smaller room. This
prevents replacement of either chosen material or missing-origin writer. -/
theorem the_flight_written_using_the_fixed_completed_arm_gives_the_same_actual_spacetime_exponential_of_the_registered_ordered_normal_pair_on_every_attained_angular_overlap
    {M S:Type*}[TopologicalSpace M][ChartedSpace E M][T2Space M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S](H:ClassificationInput (M:=M) (S:=S))
    (J:ℝ→ℝ×C→M)(κ:ℝ)(x:C)(s:Bool)(D:Set C)(openD:IsOpen D)(xx:x∈D)
    (m:C→M)(v:C→ℝ)(vs:ContinuousAt v x)(vp:∀y,0<v y)(oldF oldN:C→E)
    (rec:∀y∈D,ActualPhysicalOverlapOfTheSameCompletedWedge J κ y (m y))
    (old:∀ᶠ y in 𝓝 x,y∈D→∀k:Z→M,ActualPhysicalOverlapWrittenBy J κ y (m y) k→
      let b:=chartAt Ω y y;let p:=b.1 • eAxis 2+b.2 • eAxis 3
      let d:=mfderiv STModel STModel (k∘fun z:E=>(z 1,z 0,z 2,z 3)) p
      v y • d (if s then eAxis 0 else eAxis 1)=oldF y ∧ (v y)⁻¹ • d (if s then eAxis 1 else eAxis 0)=oldN y)
    (G:Cov2)(O:Set E)(reg:RegularSpray G O)(matched:ActualJointNormalMaterialGerm (H:=H) J κ x (m x) G O):
    let b:=chartAt Ω x x;let p:=b.1 • eAxis 2+b.2 • eAxis 3
    ∀(A:ActualChartIVP G O p)(e:E→E),(∀t,e t=A.exp (actualCornerFootPart t,actualCornerTwoNormalPart t))→
      ∀ᶠ z:Ω×C in 𝓝 (0,x),0<z.1.1→0<z.1.2→
        let ξ:=nativeArmNormalCoord x (actualOrientedArmNormalPair s v z)
        H.actualExpBase (m z.2,z.1.1 • oldF z.2+z.1.2 • oldN z.2)=
          J (κ*(e ξ) 0*(e ξ) 1/2) (Real.log ((e ξ) 0)/κ,(chartAt Ω x).symm ((e ξ) 2,(e ξ) 3)):=by
  intro b p A e w
  obtain ⟨j,own,_,R,ro,rp,sub,B,f,fb,_,_,_,_,near⟩:=matched
  have cols:=any_fixed_original_signed_writer_on_the_attained_seam_launches_its_full_two_normal_initial_state_with_the_same_original_point_future_and_past J κ x (m x) j own m D v oldF oldN s rec old
  let ξ:=fun z:Ω×C=>nativeArmNormalCoord x (actualOrientedArmNormalPair s v z)
  obtain ⟨az,ac⟩:=actualOrientedArmNormalPair_zero_and_continuity s v x vs (vp x)
  have z0:ξ (0,x)=p:=by dsimp only [ξ];rw [az];simp [nativeArmNormalCoord,p,b]
  have cx:ContinuousAt ξ (0,x):=by
    have h:ContinuousAt (nativeArmNormalCoord x) (actualOrientedArmNormalPair s v (0,x)):=by
      rw [az]
      exact nativeArmNormalCoord_continuousAt x _ (mem_chart_source Ω x)
    exact h.comp ac
  have arrive:Tendsto ξ (𝓝 ((0:Ω),x)) (𝓝 p):=by simpa only [z0] using cx.tendsto
  let L:E→L[ℝ]GeodesicState:=actualCornerFootPart.prod actualCornerTwoNormalPart
  have np:actualCornerTwoNormalPart p=0:=by
    change p 0 • eAxis 0+p 1 • eAxis 1=0;simp [p,eAxis]
  have bp:actualCornerFootPart p=p:=by change p-actualCornerTwoNormalPart p=p;rw [np,sub_zero]
  have lp:L p=(p,0):=Prod.ext bp np
  have u0:Tendsto (L∘ξ) (𝓝 ((0:Ω),x)) (𝓝 ((p,0):GeodesicState)):=by
    have cc:ContinuousAt L p:=L.continuous.continuousAt
    simpa only [lp] using cc.tendsto.comp arrive
  have da:∀ᶠ z:Ω×C in 𝓝 (0,x),L (ξ z)∈A.domain:=u0.eventually (A.domain_open.mem_nhds A.domain_mem)
  have db:∀ᶠ z:Ω×C in 𝓝 (0,x),L (ξ z)∈B.domain:=u0.eventually (B.domain_open.mem_nhds B.domain_mem)
  have fy:Tendsto (Prod.snd:Ω×C→C) (𝓝 (0,x)) (𝓝 x):=continuous_snd.continuousAt
  filter_upwards [arrive.eventually near,da,db,fy.eventually cols,fy.eventually (openD.mem_nhds xx)] with z price ua ub read zd
  intro za zb zz
  obtain ⟨foot,leg,positive⟩:=actualOrientedArmNormalPair_decomposition s v x z
  obtain ⟨a,b⟩:=positive za zb (vp z.2)
  obtain ⟨point,legs⟩:=read zd
  have path:TrueGeodesicArc G O (B.unitArc (L zz)) (Icc (0:ℝ) 1):=by
    intro t ht
    obtain ⟨inR,d⟩:=B.unitArc_true ub t ⟨(by norm_num:(-1:ℝ)≤0).trans ht.1,ht.2⟩
    exact ⟨sub inR,d⟩
  have same:=actual_short_exponential_reads_any_same_physical_unit_arc A reg (L zz) ua (B.unitArc (L zz)) path (B.unitArc_zero _)
  rw [B.unitArc_one ub] at same
  have fe:e zz=f zz:=(w _).trans (same.trans (fb _).symm)
  obtain ⟨_,_,physical,jread⟩:=price a b
  rw [←fe] at jread
  change H.actualExpBase (m z.2,_) = _
  rw [←jread,fe,←physical]
  apply congrArg H.actualExpBase
  symm
  apply Prod.ext
  · change (j∘fun z:E=>(z 1,z 0,z 2,z 3)) (actualCornerFootPart zz)=m z.2
    rw [foot];exact point
  · let diff:E→(E→L[ℝ]E):=fun z=>mfderiv STModel STModel (j∘fun z:E=>(z 1,z 0,z 2,z 3)) z
    change diff (actualCornerFootPart zz) (actualCornerTwoNormalPart zz)=_
    rw [foot,leg]
    exact legs z.1.1 z.1.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_flight_written_using_the_fixed_completed_arm_gives_the_same_actual_spacetime_exponential_of_the_registered_ordered_normal_pair_on_every_attained_angular_overlap
