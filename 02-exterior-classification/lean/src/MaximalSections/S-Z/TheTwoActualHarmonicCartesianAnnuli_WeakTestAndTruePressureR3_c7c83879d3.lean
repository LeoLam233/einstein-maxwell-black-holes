import C30RTod5TheSameActualOldGraphInAnExtraHarmonicAnnulusPaysItsOwnCartesianPressureWeakPairAndReferenceGramR4
import C30RTod5TheOriginalWeakStationaryTestKeepsItsUnweightedPairedFluxOnTheTwoActualAdditionalCartesianAnnuliR3

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X][ChartedSpace SpaceModel X]
 [IsManifold CutModel ∞ X][T2Space X][MeasurableSpace X][BorelSpace X]
 [Nonempty X][SecondCountableTopology X][CompactSpace X][PreconnectedSpace X]

set_option maxHeartbeats 0 in
/-- The genuine physical read in the two extra Cartesian rooms
suffices for the paired weak inequality and the actual graph
pressure on the whole true annulus. The input is geometric tensor
covariance, not an assumed weak inequality in a recut equation. -/
theorem c30rTod5_the_two_real_cartesian_receivers_of_the_same_solved_graph_pay_its_unweighted_weak_test_and_its_positive_pressure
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
    (setRead:∀b,(e b) '' (S b)=ann)
    (cutoff:∀b x,x∈S b→v x=u x)
    (w:SpaceModel→ℝ)(G:Cov2)(z:SpaceModel→SpaceTimeModel)
    (heightRead:∀b x,x∈S b→u∘(e b).symm=ᶠ[𝓝 (e b x)] w)
    (gSym:∀b y,y∈(e b).target→(G (z y)).transpose=G (z y))
    (gNeg:∀b y,y∈(e b).target→(G (z y)).det<0)
    (gCont:∀b i j,ContinuousOn (fun y=>G (z y) i j) (e b).target)
    (physical:∀b p x,x∈(e b).source→x∈(A.chart p).source→
      let y:=(A.chart p) x
      let H:=D.metricAt s p (actualFillingNativeADMRead p y)
      let F:=A.chart p∘(e b).symm
      let J:=actualSpatialTransferMatrix (fderiv ℝ F (e b x))
      let E:=actualFillingStationaryBlock J
      H.det<0 ∧ H.transpose=H ∧ A.metric p y=actualFillingAdaptedSpatialMetric H ∧
        DifferentiableAt ℝ F (e b x) ∧ IsUnit J.det ∧ G (z (e b x))=E.transpose*H*E):
    let R₀:=D.registerSameHeight s u
      (fun p=>(contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he p))).of_le (by simp)) P
    let flux (x:X):=∑ i:Ix3,
      chartDirectional (endUnitAxis i) (u∘(A.chart x).symm) (A.chart x x)*
        R₀.current.field x (A.chart x x) i
    let pair (y:SpaceModel):=∑i:Ix3,
      fderiv ℝ w y (endUnitAxis i)*
        stationaryGraphSpatialFlux G (fun _ j=>fderiv ℝ w y (endUnitAxis j)) (z y) i
    (∀x,x∉S true∪S false→|v x|≤B ∨ 0≤flux x)→
    (∫y in ann,(if B< |w y| then pair y else 0))≤0 ∧
      ∀y∈ann,DifferentiableAt ℝ w y ∧
        0<stationaryGraphPressure G (fun _ j=>fderiv ℝ w y (endUnitAxis j)) (z y):=by
  intro R₀ flux pair static
  let R (_:Bool) (y:SpaceModel):Matrix Ix3 Ix3 ℝ:=actualFillingAdaptedSpatialMetric (G (z y))
  have dF(b:Bool)(p x:X)(hx:x∈(e b).source∩(A.chart p).source):
      DifferentiableAt ℝ (A.chart p∘(e b).symm) (e b x):=
    (physical b p x hx.1 hx.2).2.2.2.1
  have form(b:Bool)(p x:X)(hx:x∈(e b).source∩(A.chart p).source):=
    c30rTod5_the_same_solved_graph_in_a_real_extra_cartesian_chart_has_the_literal_pressure_weak_pair_and_same_reference_gram
      A D s u U he P zero (e b) x p hx.2 hx.1 G (z (e b x))
      (gSym b _ ((e b).map_source hx.1)) (gNeg b _ ((e b).map_source hx.1))
      (physical b p x hx.1 hx.2).1 (physical b p x hx.1 hx.2).2.1
      (physical b p x hx.1 hx.2).2.2.1 (dF b p x hx)
      (physical b p x hx.1 hx.2).2.2.2.2.1 (physical b p x hx.1 hx.2).2.2.2.2.2
  have Γ(b:Bool)(p x:X)(hx:x∈(e b).source∩(A.chart p).source):
      R b (e b x)=actualNativeSpatialMetricPull (A.metric p) (A.chart p∘(e b).symm) (e b x):=
    (form b p x hx).1
  have rho(b:Bool):ContinuousOn (actualHorizontalChartDensity (R b)) (e b).target:=by
    have C:ContinuousOn (R b) (e b).target:=
      continuousOn_pi.mpr (fun i=>continuousOn_pi.mpr (fun j=>gCont b i.succ j.succ))
    exact Real.continuous_sqrt.comp_continuousOn ((by fun_prop : Continuous (fun a:Matrix Ix3 Ix3 ℝ=>a.det)).comp_continuousOn C)
  have Height(b:Bool)(x:X)(Xx:x∈S b):w (e b x)=u x:=by
    have t: (u∘(e b).symm) (e b x)=w (e b x):=(heightRead b x Xx).eq_of_nhds
    rw [Function.comp_apply,(e b).left_inv (sub b Xx)] at t
    exact t.symm
  have actual(b:Bool)(x:X)(Xx:x∈S b):actualHorizontalChartDensity (R b) (e b x)*flux x=pair (e b x):=by
    have H:=(form b x x ⟨sub b Xx,A.memSource x⟩).2.2.2
    have W:fderiv ℝ (u∘(e b).symm) (e b x)=fderiv ℝ w (e b x):=(heightRead b x Xx).fderiv_eq
    rw [W] at H
    exact H
  refine ⟨c30rTod5_the_original_padded_test_on_the_old_graph_can_be_read_in_its_physical_extra_annuli_without_replacing_any_chart
    A D s u v U V he P zero B Bp localized e base R S ann ms sub apart setRead cutoff dF Γ w G z Height rho actual static,?_⟩
  intro y hy
  obtain ⟨x,Xx,rfl⟩:=show y∈(e true) '' S true from (setRead true).symm ▸ hy
  have H:=(form true x x ⟨sub true Xx,A.memSource x⟩).2.1
  have P₀:=(form true x x ⟨sub true Xx,A.memSource x⟩).2.2.1
  change 0<stationaryGraphPressure G (fun _ j=>fderiv ℝ (u∘(e true).symm) (e true x) (endUnitAxis j)) (z (e true x)) at P₀
  rw [(heightRead true x Xx).fderiv_eq] at P₀
  exact ⟨H.congr_of_eventuallyEq (heightRead true x Xx).symm,P₀⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_real_cartesian_receivers_of_the_same_solved_graph_pay_its_unweighted_weak_test_and_its_positive_pressure
