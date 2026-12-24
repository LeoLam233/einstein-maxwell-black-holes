import C30RTod5TheSameSolvedTwoOuterAnnuliPayTheirUnweightedCurrentSharpWeakTestInTheIndependentOriginalReferenceMeasure
import C30RTod5TheStaticOuterPartOfTheSameActuallySolvedOldGraphPaysItsNonnegativeWeakComparisonInTheVerySameNativeVolumeR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix MeasureTheory
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X][ChartedSpace SpaceModel X]
  [IsManifold CutModel ∞ X][CompactSpace X][PreconnectedSpace X][T2Space X][SecondCountableTopology X][Nonempty X]
  [MeasurableSpace X][BorelSpace X]

set_option maxHeartbeats 0 in
/-- All analytic inputs on the Cartesian annuli are read from the
same true smooth deformed solution in its unchanged reference volume. The static part is never assigned
an extra Cartesian chart: in each old native chart its genuine
physical flux is nonnegative because its mixed covariant row
vanishes. -/
theorem c30rTod5_the_same_true_parameter_solution_pays_its_smooth_harmonic_height_its_positive_pressure_and_the_unweighted_weak_test_in_the_original_reference_density
    (A:ActualSpatialMetricAtlas X)[IsFiniteMeasure A.volume]
    (D:ActualFillingNativeADMAtlas A)(s:ℝ)(u v:X→ℝ)
    (U:ContMDiff CutModel RModel ∞ u)(V:ContMDiff CutModel RModel ∞ v)
    (he:∀x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
    (B:ℝ)(Bp:0<B)(localized:∀x,|v x|≤B ∨ v=ᶠ[𝓝 x] u)
    (e:Bool→OpenPartialHomeomorph X SpaceModel)(base:X)
    (S:Bool→Set X)(ann:Set SpaceModel)
    (ms:∀ b,MeasurableSet (S b))(sub:∀ b,S b⊆(e b).source)
    (apart:Disjoint (S true) (S false))
    (setRead:∀b,(e b) '' (S b)=ann)(cutoff:∀b x,x∈S b→v x=u x)
    (w:SpaceModel→ℝ)(G:Cov2)(z:SpaceModel→SpaceTimeModel)
    (heightRead:∀b x,x∈(e b).source→u∘(e b).symm=ᶠ[𝓝 (e b x)] w)
    (gSym:∀b y,y∈(e b).target→(G (z y)).transpose=G (z y))
    (gNeg:∀b y,y∈(e b).target→(G (z y)).det<0)
    (R:Bool→SpaceModel→Matrix Ix3 Ix3 ℝ)(refC:∀b,ContinuousOn (R b) (e b).target)
    (physical:∀b p x,x∈(e b).source→x∈(A.chart p).source→
      let y:=(A.chart p) x
      let H:=D.metricAt s p (actualFillingNativeADMRead p y)
      let F:=A.chart p∘(e b).symm
      let J:=actualSpatialTransferMatrix (fderiv ℝ F (e b x))
      let E:=actualFillingStationaryBlock J
      H.det<0 ∧ H.transpose=H ∧ R b (e b x)=actualNativeSpatialMetricPull (A.metric p) F (e b x) ∧
        ContDiffAt ℝ ∞ F (e b x) ∧ IsUnit J.det ∧ G (z (e b x))=E.transpose*H*E)
    (static:∀x,x∉S true∪S false→|v x|≤B ∨
      let G:=D.metricAt s x (actualFillingNativeADMRead x (A.chart x x))
      G.det<0 ∧ G.transpose=G ∧ (G⁻¹) 0 0<0 ∧
      (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀a b,actualFillingPair4 G a b=graphMinkowskiPair (L a) (L b)) ∧ ∀i:Ix3,G i.succ 0=0):
    let f (y:SpaceModel):=∑i:Ix3,
      fderiv ℝ w y (endUnitAxis i)*
        stationaryGraphSpatialFlux G (fun _ j=>fderiv ℝ w y (endUnitAxis j)) (z y) i
    (∫y in ann,(if B< |w y| then f y else 0))≤0 ∧
      ContDiffOn ℝ ∞ w (e true).target ∧
      ∀y∈(e true).target,0<stationaryGraphPressure G (fun _ j=>fderiv ℝ w y (endUnitAxis j)) (z y):=by
  intro f
  have hyp(b:Bool)(p x:X)(he:x∈(e b).source)(hx:x∈(A.chart p).source):=
    physical b p x he hx
  have data:∀b p x,x∈(e b).source→x∈(A.chart p).source→
      let y:=(A.chart p) x
      let H:=D.metricAt s p (actualFillingNativeADMRead p y)
      let F:=A.chart p∘(e b).symm
      let J:=actualSpatialTransferMatrix (fderiv ℝ F (e b x))
      let E:=actualFillingStationaryBlock J
      H.det<0 ∧ H.transpose=H ∧ R b (e b x)=actualNativeSpatialMetricPull (A.metric p) F (e b x) ∧
        DifferentiableAt ℝ F (e b x) ∧ IsUnit J.det ∧ G (z (e b x))=E.transpose*H*E:=by
    intro b p x xe xp
    obtain ⟨neg,sym,gram,f,Ju,tensor⟩:=physical b p x xe xp
    exact ⟨neg,sym,gram,f.differentiableAt (by simp),Ju,tensor⟩
  have wS(p:X):ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target:=
    contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he p))
  obtain ⟨weak,_⟩:=
    c30rTod5_both_true_cartesian_annuli_pay_their_present_physical_flux_using_only_the_independently_registered_old_reference_density
      A D s u v U V he P zero B Bp localized e base S ann ms sub apart setRead cutoff w G z
      (fun b x X=>heightRead b x (sub b X)) gSym gNeg R refC data (by
        intro x hx
        rcases static x hx with h|⟨neg,sym,clock,L,mix⟩
        · exact Or.inl h
        · exact Or.inr (c30rTod5_the_static_region_pays_the_nonnegative_flux_of_the_same_actual_old_maximal_graph_in_its_existing_atlas
            A D s u U he P zero x x (A.memSource x) neg sym clock L mix))
  refine ⟨weak,?_,?_⟩
  · intro y yt
    let x:=(e true).symm y
    have xe:x∈(e true).source:=(e true).map_target yt
    have ey:e true x=y:=(e true).right_inv yt
    have S:=A.memSource x
    have t:ContDiffAt ℝ ∞ (A.chart x∘(e true).symm) y:=ey ▸ (hyp true x x xe S).2.2.2.1
    have yx:(A.chart x∘(e true).symm) y=A.chart x x:=rfl
    have sc:ContDiffAt ℝ ∞ ((u∘(A.chart x).symm)∘(A.chart x∘(e true).symm)) y:=
      ((wS x).contDiffAt (by rw [yx];exact (A.chart x).open_target.mem_nhds ((A.chart x).map_source S))).comp _ t
    let O:=(e true).target∩(e true).symm ⁻¹' (A.chart x).source
    have Oo:IsOpen O:=(e true).continuousOn_symm.isOpen_inter_preimage (e true).open_target (A.chart x).open_source
    have yO:y∈O:=⟨yt,S⟩
    have E:((u∘(A.chart x).symm)∘(A.chart x∘(e true).symm))=ᶠ[𝓝 y] u∘(e true).symm:=
      (Oo.eventually_mem yO).mono (fun y hy=>congrArg u ((A.chart x).left_inv hy.2))
    have ee:u∘(e true).symm=ᶠ[𝓝 y]w:=by rw [←ey];exact heightRead true x xe
    exact (sc.congr_of_eventuallyEq (E.trans ee).symm).contDiffWithinAt
  · intro y yt
    let x:=(e true).symm y
    have xe:x∈(e true).source:=(e true).map_target yt
    have ey:e true x=y:=(e true).right_inv yt
    have xp:=A.memSource x
    obtain ⟨neg,sym,gram,fd,Ju,tensor⟩:=data true x x xe xp
    obtain ⟨_,pr,_⟩:=
      c30rTod5_the_same_true_deformed_maximal_graph_passes_its_unweighted_cartesian_weak_pair_through_its_independent_original_volume
        A D s u U he P zero (e true) x x xp xe G (z (e true x)) (R true (e true x))
        (gSym true _ ((e true).map_source xe)) (gNeg true _ ((e true).map_source xe))
        neg sym gram fd Ju tensor
    change 0<stationaryGraphPressure G (fun _ j=>fderiv ℝ (u∘(e true).symm) (e true x) (endUnitAxis j)) (z (e true x)) at pr
    rw [(heightRead true x xe).fderiv_eq,ey] at pr
    exact pr

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_parameter_solution_pays_its_smooth_harmonic_height_its_positive_pressure_and_the_unweighted_weak_test_in_the_original_reference_density
