import C30RTod6TheSameUncutDegenerateEndOfTheLimitingHorizontalSectionHasItsOwnAllAnglePhysicalRegraphAndEveryGenuineScaledHeightPowerR2
import C30RTod6TheSameUncutZeroGraphOnEveryActualDegenerateEndPaysItsRealBufferedWeakEquationAndUniformlyVanishingHolderSlopesBeforeAnySecondDerivativeEstimate
import C30RTod6OneActualNonstationaryExtremeRoofWithItsTrueSmallSlopesAndAllMetricJetsPaysEverySubcriticalSpatialDerivativeOnAFixedInnerBall
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
variable {M S C:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C][CompactSpace C][PreconnectedSpace C][Nonempty C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
set_option maxRecDepth 8192 in
/-- The single uncut physical section is recut only once on its actual
extreme end. In each original angular chart the buffer is fixed before
the exponent, derivative order or real scale is chosen. -/
theorem c30rTod6_the_same_actual_uncut_extreme_section_has_all_true_scaled_fixed_alpha_derivatives_at_every_subcritical_rate_without_a_new_limit_graph
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(time:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (e:OpenPartialHomeomorph Q (ℝ×C))(P:StationaryFlow C)(l a:ℝ)
    (B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e P l)
    (target:e.target=Ioi a×ˢ(univ:Set C))
    (u:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiffOn I₃ CutModel ∞ e.symm e.target→ContMDiff CutModel RModel ∞ u→
    (∀q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H u q))→
    (∀β:ℝ,0<β→β<1→∃b A:ℝ,0≤A ∧ ∀q∈e.source,b≤(e q).1→
      |u q|≤A+(1+32*β)*(Real.exp (-(e q).1))^(-β))→
    (∀i:C,let k:=chartAt Ω i
      let p:=c30rTod5ExtremeRatioOneSpatialFoot (k i)
      let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
      let X₀:=originalChargedScaledCorotatingEvent B.J i B.Γ B.Φ
      let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X₀ ε∘Ψ) (c30rGlobalSharpTensor Qe 0)
      ∃O:Opens E,actualAxisRepack.symm (0,p)∈O ∧ ∃δ>0,∀n:ℕ,∀a b:Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) δ,∀z∈O,
        ‖iteratedFDeriv ℝ n (fun y=>G ε y a b) z‖≤C)→
    let σ:=orientedStationaryTime B.up 1
    let rad:=fun d:ℝ=>Real.exp (-d)
    let f:=fun z:ℝ×C=>σ*u (e.symm z)
    ∃b>max a l,∃h:ℝ×C→ℝ,
      ContMDiffOn I₃ RModel ∞ h (Ioi b×ˢ(univ:Set C)) ∧
      EqOn (h∘(fun z:ℝ×C=>(z.1,B.Φ (P.eval (f z) z.2,rad z.1*f z)))) f (Ioi b×ˢ(univ:Set C)) ∧
      (∀d>b,∀y:C,h (d,y)=σ*u (e.symm (d,P.eval (-h (d,y)) (B.Φ (y,-(rad d*h (d,y))))))) ∧
      ∀i:C,let k:=chartAt Ω i
        let p:=c30rTod5ExtremeRatioOneSpatialFoot (k i)
        let w:=fun ε (x:V)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
        ∃R>0,∀ξ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p R,
          ‖iteratedFDeriv ℝ n (w ε) x‖≤c*ε^ξ:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro es us laws prices ambient σ rad f
  obtain ⟨b,bp,h,hs,relabel,formula,small⟩:=
    c30rTod6_the_same_uncut_extreme_limit_section_has_one_whole_angle_fixed_alpha_regraph_and_its_actual_scaled_height_keeps_every_subcritical_power N Qe T time e P l a B target u gap es us laws prices
  have half:∃θ>0,∃c≥0,∀ε∈Ioo (0:ℝ) θ,∀y∈Icc (1/4:ℝ) 4,∀ζ:C,
     b< -Real.log (ε*y) ∧ |ε*h (-Real.log (ε*y),ζ)|≤c*ε^(1-(1/2:ℝ)):=by
    obtain ⟨θ,tp,c,cp,all⟩:=small (1/2) (by norm_num) (by norm_num)
    exact ⟨θ,tp,c,cp,fun ε he y hy ζ=>⟨(all ε he y hy ζ).1,(all ε he y hy ζ).2.2.1⟩⟩
  have physical:=c30rTod6_the_same_uncut_extreme_end_pays_its_own_uniform_first_holder_slopes_and_true_weak_equation_on_every_prescribed_physical_angular_neighborhood N Qe u gap e P a b l B target h es us laws hs formula half
  refine ⟨b,bp,h,hs,relabel,formula,?_⟩
  intro i k p w
  let F:=c30rTod5CanonicalTravelSlots
  let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
  let X:=fun ε=>originalChargedScaledCorotatingEvent B.J i B.Γ B.Φ ε∘Ψ
  let q:=fun ε (z:E)=>e.symm (-Real.log (ε*(F z).2.1),P.eval (-((F z).1/ε)) (B.Φ (k.symm (F z).2.2,-((F z).2.1*(F z).1))))
  let Y:=fun ε z=>(N.product (σ*((F z).1/ε),q ε z)).val
  let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe 0)
  let g:=fun ε=>restMassActualNativeSpacetimeTensorPull (Y ε) (c30rGlobalSharpTensor Qe 0)
  obtain ⟨O,pO,δ,δp,raw⟩:=ambient i
  obtain ⟨W,K,r,θ,α,D,m,ℓ,ν,A,A₁,WO,_,Kc,Kv,KW,rp,θp,ap,a1,Dp,mp,lp,np,Ap,A₁p,fields,slopes⟩:=physical i O pO
  let τ₀:=min δ θ
  have τp:0<τ₀:=lt_min δp θp
  have time₁(ε:ℝ)(he:ε∈Ioo 0 τ₀):ε∈Ioo 0 θ:=⟨he.1,he.2.trans_le (min_le_right _ _)⟩
  have time₀(ε:ℝ)(he:ε∈Ioo 0 τ₀):ε∈Ioo 0 δ:=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have metric(n:ℕ)(i j:Ix4):∃C≥0,∀ε∈Ioo (0:ℝ) τ₀,∀z∈K,‖iteratedFDeriv ℝ n (fun y=>g ε y i j) z‖≤C:=by
    obtain ⟨c,cp,paid⟩:=raw n i j
    refine ⟨c,cp,?_⟩
    intro ε he z hz
    have germ:(fun y=>g ε y i j)=ᶠ[𝓝 z] (fun y=>G ε y i j):=by
      filter_upwards [W.isOpen.eventually_mem (KW hz)] with v hv
      exact congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (((fields ε (time₁ ε he)).1 hv).symm)
    rw [(germ.iteratedFDeriv ℝ n).eq_of_nhds]
    exact paid ε (time₀ ε he) z (WO (KW hz))
  have slopeMin(t:ℝ)(tp:0<t):∃η∈Ioc (0:ℝ) τ₀,∀ε∈Ioo (0:ℝ) η,∀x∈ball p r,∀j:Ix3,|fderiv ℝ (w ε) x (endUnitAxis j)|≤t:=by
    obtain ⟨η,ηθ,pr⟩:=slopes t tp
    exact ⟨min η τ₀,⟨lt_min ηθ.1 τp,min_le_right _ _⟩,fun ε he=>pr ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩⟩
  have size(γ:ℝ)(hg:γ∈Ioo (0:ℝ) 1):∃c≥0,∃a₁>0,∀ε∈Ioo (0:ℝ) a₁,∀x∈ball p r,|w ε x|≤c*ε^γ:=by
    obtain ⟨a₁,ap,c,cp,hi⟩:=small (1-γ) (by linarith only [hg.2]) (by linarith only [hg.1])
    refine ⟨c,cp,min a₁ τ₀,lt_min ap τp,?_⟩
    intro ε he x hx
    have hθ:ε∈Ioo (0:ℝ) θ:=time₁ ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
    have xrow:=((fields ε hθ).2.2.2.2.2.1 x hx).2.2
    have val:=(hi ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ (x 0) ⟨xrow.1.le,xrow.2.le⟩ (k.symm (x 1,x 2))).2.2.1
    have exponent:(1:ℝ)-(1-γ)=γ:=by ring
    simpa only [exponent] using val
  obtain ⟨R,hR,all⟩:=c30rTod6_the_original_extreme_nonlinear_roof_with_its_own_time_source_and_ambient_metric_jets_pays_each_derivative_at_every_strictly_subcritical_rate
     g w W K p r τ₀ α D m ℓ ν A A₁ Kc Kv KW rp τp ap a1 Dp mp lp np Ap A₁p
     (fun ε he=>by
       obtain ⟨_,metric,slots,two,sm,position,holder,weak⟩:=fields ε (time₁ ε he)
       exact ⟨metric,slots,two,sm,fun x hx=>⟨(position x hx).1,(position x hx).2.1⟩,holder,weak⟩)
     slopeMin metric size
  exact ⟨R,hR.1,all⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_actual_uncut_extreme_section_has_all_true_scaled_fixed_alpha_derivatives_at_every_subcritical_rate_without_a_new_limit_graph
