import C30RTod6TheOneActualPuncturedLimitOfTheOriginalZerosRetainsTheEndWideNativeTimeAngleAndClockFloorInItsOwnPhysicalMovingRadiusAndAngularUnits
import C30RTod6EveryTruePositiveRegularPointOfThePuncturedLimitSelectsItsOwnPhysicalRindlerCenterAndReadsItsGradientAndPressureFromTheSequenceAtThatExactRadius
import C30RTod6TheThreeActualNormalizedRoofSlopesOfTheRecedingMaximalFillingsSupplyTheWholeRegularRimExtractionInTheOriginalCorotatingMeridianAtTheSameMovingEvents
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}
attribute [local irreducible] graphActualClockSquare graphActualTemporalObserver stationaryGraphNormalCoord stationaryGraphPressure

private theorem oneRealRadialScaleAndAngularChartOfTheIncomingLimitAtItsActualRecentredFoot
 (ε:ℝ)(ep:0<ε)(y:Ω)(r:ℝ)(b:Ω):
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let q:=C (r,b)
 ε*q 0=r ∧ y+ε • (q 1,q 2)=b ∧
 ∀a:V,C (r*a 0,(b.1+r*a 1,b.2+r*a 2))=c30rTod6TrueRindlerSpatialRecenter (q 0) (q 1,q 2) a:=by
 intro C q
 have sl(p:P): (C p) 0=p.1/ε ∧ (C p) 1=(p.2.1-y.1)/ε ∧ (C p) 2=(p.2.2-y.2)/ε:=by
   simp [C,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,div_eq_mul_inv]
 obtain ⟨u₀,u₁,u₂⟩:=sl (r,b)
 change q 0=r/ε at u₀
 change q 1=(b.1-y.1)/ε at u₁
 change q 2=(b.2-y.2)/ε at u₂
 refine ⟨by rw [u₀];field_simp [ep.ne'],?_,?_⟩
 · apply Prod.ext <;> simp [u₁,u₂,ep.ne'] <;> field_simp [ep.ne'] <;> ring
 · intro a
   obtain ⟨c₀,c₁,c₂⟩:=sl (r*a 0,(b.1+r*a 1,b.2+r*a 2))
   apply PiLp.ext;intro i;fin_cases i
   · change C (r*a 0,(b.1+r*a 1,b.2+r*a 2)) 0=(c30rTod6TrueRindlerSpatialRecenter (q 0) (q 1,q 2) a) 0
     rw [c₀];simp [c30rTod6TrueRindlerSpatialRecenter,endUnitAxis,u₀];ring
   · change C (r*a 0,(b.1+r*a 1,b.2+r*a 2)) 1=(c30rTod6TrueRindlerSpatialRecenter (q 0) (q 1,q 2) a) 1
     rw [c₁];simp [c30rTod6TrueRindlerSpatialRecenter,endUnitAxis,u₀,u₁];ring
   · change C (r*a 0,(b.1+r*a 1,b.2+r*a 2)) 2=(c30rTod6TrueRindlerSpatialRecenter (q 0) (q 1,q 2) a) 2
     rw [c₂];simp [c30rTod6TrueRindlerSpatialRecenter,endUnitAxis,u₀,u₂];ring

/-- Uniform gradient and strictly positive pressure on the entire actual
positive regular graph come from the *same* compact zeros as its smooth
jet limit. Recentring uses the inverse meridian itself; the old and new
heights, pressures, and time observers are not supplied twice. -/
theorem c30rTod6_the_true_spatial_regraph_of_the_punctured_limit_gets_one_uniform_regular_slope_and_pressure_from_its_actual_filling_normals_even_as_the_physical_radius_goes_to_zero
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(G₁:Cov2)(μ ν κ ε δ cap B τ M₀ A b:ℝ)
 (kp:0<κ)(ep:0<ε)(tp:0<τ)(Ap:0≤A)(bp:0<b)(y:Ω)(O:Opens Ω)
 (s:ℕ→ℝ)(sd:∀n,s n∈Icc δ 1)(h:ℕ→V→ℝ)(d:ℕ→ℕ)(co:Tendsto d atTop atTop)
 (s₀:ℝ)(is₀:s₀∈Icc δ 1)(ss:Tendsto (fun n=>s (d n)) atTop (𝓝 s₀))
 (h₀:V→ℝ)(ρ w:P→ℝ):
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s) μ ν κ ε y
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let t:=fun p:P=>κ*h₀ (C p)
 let Q:=c30rTod6TrueRegularSpatialFoot
 let U:Set P:=Ioo (0:ℝ) cap×ˢ(O:Set Ω)
 let Up:Set P:=Ioo (0:ℝ) (cap/2)×ˢ(O:Set Ω)
 let Breg:=actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) G₁
 let v:=w∘Q
 let jr:=actualGraphTiltedRepackImmersion v
 ContDiffOn ℝ ∞ t U→ContDiffOn ℝ ∞ w Up→
 (∀p∈Up,(ρ p,p.2)∈U ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2)) ∧
    ∀a∈Ioo (0:ℝ) cap,a*Real.cosh (t (a,p.2))=p.1→a=ρ p)→
 (∀p∈U,let q:=C p
   DifferentiableAt ℝ h₀ q ∧
   (∃a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s h,
      q∈ball a.z (2*a.R) ∧ a.H=B) ∧
   Tendsto (fun n=>actualGraphFullJetDisplay (h (d n)) q) atTop (𝓝 (actualGraphFullJetDisplay h₀ q)) ∧
   (∀ᶠ n in atTop,let z:=actualGraphTiltedRepackImmersion (h n) q
     let pp:=actualGraphVerticalPhysicalSlope (h n)
     τ/(q 0)^2≤graphActualClockSquare (G (s n)) (axisRead 0) z ∧
     -chartB (G (s n)) z (stationaryGraphNormalCoord (G (s n)) pp z) (graphActualTemporalObserver (G (s n)) (axisRead 0) z)≤M₀) ∧
   (∀a:ℝ,|a|≤B→let z:=actualAxisRepack.symm (a,endUnitAxis 0)
    let Gc:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s₀) μ ν κ (ε*q 0) (y+ε • (q 1,q 2))
    IsUnit (Gc z).det ∧ (Gc z).transpose=Gc z ∧
    (∃T:E≃L[ℝ]E,∀u v,chartB Gc z u v=graphMinkowskiPair (T u) (T v)) ∧ Gc z 0 0≤ -τ))→
 ∀x:V,Q x∈Up→
 let z:=(c30rTod6PhysicalNullRelabel μ ν) (jr x)
 ContMDiffAt NativeSpaceTimeModel STModel ∞ X z→
 G₁ z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s₀) z→
 IsUnit (Breg (jr x)).det→(Breg (jr x)).transpose=Breg (jr x)→
 b^2≤ -Breg (jr x) 0 0→(∀i:Ix4,|Breg (jr x) i i|≤A)→
 let c:=(2*Real.exp (κ*B)/κ)/Real.sqrt τ
 let D:=Real.sqrt (A+c^2)
 ‖fderiv ℝ v x‖≤3*(M₀*(D+c)/b) ∧
 (2*M₀*c)⁻¹^2≤stationaryGraphPressure Breg (actualGraphVerticalPhysicalSlope v) (jr x):=by
 intro G C t Q U Up Breg v jr ts ws inv paid x xp zz xs raw det sym side entries c₁ D
 let r:=ρ (Q x)
 let ang:Ω:=(x 1,x 2)
 let p:P:=(r,ang)
 let q:=C p
 have pu:p∈U:=(inv (Q x) xp).1
 have rp:0<r:=pu.1.1
 have prop:=oneRealRadialScaleAndAngularChartOfTheIncomingLimitAtItsActualRecentredFoot ε ep y r ang
 obtain ⟨rr,bb,spatial⟩:=prop
 change ε*q 0=r at rr
 change y+ε • (q 1,q 2)=ang at bb
 have qp:0<q 0:=(mul_pos_iff_of_pos_left ep).mp (rr.symm ▸ rp)
 let S₁:=c30rTod6TrueRindlerSpatialRecenter (q 0) (q 1,q 2)
 let center:=endUnitAxis 0
 have same:S₁ center=q:=by
   apply PiLp.ext;intro i;fin_cases i <;> simp [S₁,center,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]
 obtain ⟨diff,⟨card,inside,hcard⟩,jets,pr,material⟩:=paid p pu
 obtain ⟨_,hv,pp,cl,an⟩:=c30rTod6_the_actual_punctured_limit_of_the_original_filling_zeros_retains_the_end_wide_measured_time_angle_and_radius_independent_central_clock_floor_in_its_own_physical_units
   X (fun a=>c30rGlobalSharpTensor Qe a) μ ν κ ε δ τ M₀ tp y s sd h d co s₀ is₀ ss h₀ q qp diff card inside jets pr
 let J:=fun a:V=>(r*a 0,(ang.1+r*a 1,ang.2+r*a 2))
 let wr:=fun a:V=>t (J a)/κ
 let Gc:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s₀) μ ν κ r ang
 let z:=actualGraphTiltedRepackImmersion wr center
 let P₁:=actualGraphVerticalPhysicalSlope wr
 have roofs:wr=h₀∘S₁:=by
   funext a
   change κ*h₀ (C (J a))/κ=h₀ (S₁ a)
   have exactPoint:C (J a)=S₁ a:=spatial a
   rw [exactPoint];field_simp [kp.ne']
 have height:|h₀ q|≤B:=by
   change |h₀ (S₁ center)|≤card.H at hv
   rwa [same,hcard] at hv
 have equal:z=actualAxisRepack.symm (h₀ q,center):=by
   change actualAxisRepack.symm (wr center,center)=_
   rw [roofs,Function.comp_apply,same]
 have normals:0<stationaryGraphPressure Gc P₁ z ∧ τ≤graphActualClockSquare Gc (axisRead 0) z ∧
    -chartB Gc z (stationaryGraphNormalCoord Gc P₁ z) (graphActualTemporalObserver Gc (axisRead 0) z)≤M₀:=by
   dsimp only [Gc,P₁,z]; rw [roofs,←rr,←bb];exact ⟨pp,cl,an⟩
 have atc:=material (h₀ q) height
 change IsUnit ((c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s₀) μ ν κ (ε*q 0) (y+ε • (q 1,q 2))) (actualAxisRepack.symm (h₀ q,center))).det ∧ _ at atc
 rw [rr,bb,←equal] at atc
 obtain ⟨dc,sy,lor,oldtime⟩:=atc
 have time:chartB Gc z (eAxis 0) (eAxis 0)<0:=by
   rw [chartB_eval];simp [eAxis];exact oldtime.trans_lt (neg_neg_of_pos tp)
 have hh:|t (r,ang)/κ|≤B:=by
   change |κ*h₀ q/κ|≤B
   rw [show κ*h₀ q/κ=h₀ q by field_simp [kp.ne']];exact height
 have cons:∀ᶠ n:ℕ in atTop,stationaryGraphPressure Gc P₁ z≤stationaryGraphPressure Gc P₁ z ∧ τ≤graphActualClockSquare Gc (axisRead 0) z ∧
   -chartB Gc z (stationaryGraphNormalCoord Gc P₁ z) (graphActualTemporalObserver Gc (axisRead 0) z)≤M₀:=
   Eventually.of_forall (fun _=>⟨le_rfl,normals.2⟩)
 obtain ⟨_,_,dg,pos⟩:=c30rTod6_every_point_on_the_true_positive_regular_half_of_the_parameter_limit_is_its_own_physical_center_and_receives_the_full_uniform_gradient_and_pressure_price_there
   Qe s₀ X G₁ t ρ w O O.isOpen cap κ μ ν B τ M₀ A b (stationaryGraphPressure Gc P₁ z) kp tp Ap bp normals.1
   (fun _=>Gc) (fun _=>P₁) (fun _=>z) x xp ts ws inv hh xs raw dc det sy sym lor
   (fun _ _=>tendsto_const_nhds) (fun _=>tendsto_const_nhds) cons time side entries
 exact ⟨dg,pos⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_spatial_regraph_of_the_punctured_limit_gets_one_uniform_regular_slope_and_pressure_from_its_actual_filling_normals_even_as_the_physical_radius_goes_to_zero
