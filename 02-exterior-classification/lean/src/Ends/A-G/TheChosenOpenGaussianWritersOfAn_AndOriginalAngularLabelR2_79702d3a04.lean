import C30RSeatEndsOnEitherInvariantArmTheOneGlobalPhysicalTubeCarriesEveryOldStationaryTimeOnExactlyTheOriginalAngularOrbitWithItsTrueExponentialClockR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_actual_normal_exponential_reader_chosen_on_each_original_ordinary_arm_is_physically_continuous_at_every_nearby_positive_pair_and_angular_label
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×E))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(T a:ℝ)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K:Set ↥C)(D:↥C→Set ↥C)(write:↥C→Ω×↥C→M)
    (reg:ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up C inv T a B h K D write):
    ∀i:C, i∈D i ∧ ∀ᶠ z:Ω×C in 𝓝 (0,i),0<z.1.1→0<z.1.2→ContinuousAt (write i) z:=by
  classical
  rcases reg with ⟨ch,man,obs,Bt,w,N,pv,cost,moves,geom,own,corr,views,chart⟩
  letI :ChartedSpace Ω C:=ch
  letI :IsManifold 𝓘(ℝ,Ω) ∞ C:=man
  let Q:=if up then H else H.horizonTimeReverse
  let κ:=Real.log a/T
  let L:=fun y:C=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (obs y.val.val.point))
  let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L u.2) (Real.exp (κ*u.1-w u.2)-(Bt T u.2).1/(a-1))).1
  let J:=fun (r:ℝ)(u:ℝ×C)=>Q.actualExpBase (V u,r • N u)
  obtain ⟨D',C₀,v,_,_,vsm,vp,_,_,Dread,writes,member,_⟩:=
    (show ActualNamedOriginalArmFlightAtlas (H:=H) U C b B h up J κ T K D write from views)
  have vc:=vsm.continuous
  have vder:Continuous (fun z:Ω×C=>v z.2):=vc.comp continuous_snd
  have invder:Continuous (fun z:Ω×C=>(v z.2)⁻¹):=vder.inv₀ (fun z=>(vp z.2).ne')
  have aa:Continuous (fun z:Ω×C=>z.1.1*v z.2):=(continuous_fst.comp continuous_fst).mul vder
  have bb:Continuous (fun z:Ω×C=>z.1.2*(v z.2)⁻¹):=(continuous_snd.comp continuous_fst).mul invder
  have pc:Continuous (actualOrientedArmNormalPair up v):=by
    cases up
    · exact (bb.prodMk aa).prodMk continuous_snd
    · exact (aa.prodMk bb).prodMk continuous_snd
  intro i
  let e:=chartAt Ω i
  let ξ:=fun z:Ω×C=>nativeArmNormalCoord i (actualOrientedArmNormalPair up v z)
  have f0:ξ (0,i)=nativeArmOriginalCenter i:=by
    rw [show ξ (0,i)=nativeArmNormalCoord i (actualOrientedArmNormalPair up v (0,i)) from rfl,
        (actualOrientedArmNormalPair_zero_and_continuity up v i vc.continuousAt (vp i)).1]
    simp [nativeArmNormalCoord,nativeArmOriginalCenter,eAxis]
  have ξc(z:Ω×C)(src:z.2∈e.source):ContinuousAt ξ z:=by
    have hsrc:(actualOrientedArmNormalPair up v z).2∈e.source:=by cases up <;> exact src
    exact (nativeArmNormalCoord_continuousAt i (actualOrientedArmNormalPair up v z) hsrc).comp (f:=actualOrientedArmNormalPair up v) pc.continuousAt
  have sr:i∈e.source:=mem_chart_source _ _
  have hit:∀ᶠ z:Ω×C in 𝓝 (0,i),ξ z∈(D' i).U:=(ξc _ sr).eventually ((D' i).U.isOpen.mem_nhds (f0.symm ▸ (D' i).zero))
  have use:∀ᶠ z:Ω×C in 𝓝 (0,i),z.2∈e.source:=continuous_snd.continuousAt.eventually (e.open_source.mem_nhds sr)
  refine ⟨(congrFun Dread i) ▸ (member i).2,?_⟩
  filter_upwards [hit,use] with z hz src
  intro p q
  have pos:0<(ξ z) 0 ∧ 0<(ξ z) 1:=(actualOrientedArmNormalPair_decomposition up v i z).2.2 p q (vp _)
  have g:PhysicalRegularAt ((actualArmSpacetimeRead J κ i)∘(D' i).e) (ξ z):=((D' i).properties _ hz).2.2 pos.1 pos.2 |>.1
  have act:write i=((actualArmSpacetimeRead J κ i)∘(D' i).e)∘ξ:=(congrFun writes i).symm
  rw [act];exact g.1.continuousAt.comp (f:=ξ) (ξc z src)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_normal_exponential_reader_chosen_on_each_original_ordinary_arm_is_physically_continuous_at_every_nearby_positive_pair_and_angular_label
