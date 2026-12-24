import C30RTod6TheTrueBaseMetricUnitNormalOfTheSameFiniteEndGraphReadsExactlyItsSharpGraphLapseTimesItsOwnCubeRoot
import integration_tod3.StationaryActualGlobalThetaJet

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform Tod3.Recovery
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)}

private theorem tod6_Ernst_continuous_at_the_actual_exterior_event
 (Q:ActualNormalizedErnstPotentials H)(y:M)(hy:y∈H.outside):
 ContinuousAt (actualPhysicalErnst H Q.a Q.b Q.ψ) y:=by
 let e:=extChartAt STModel y
 have ys:y∈e.source:=mem_extChartAt_source y
 have ey:e.symm (e y)=y:=e.left_inv ys
 have hd:e.symm (e y)∈H.outside:=by rw [ey];exact hy
 have reg:DifferentiableAt ℝ (actualPhysicalErnst H Q.a Q.b Q.ψ ∘ e.symm) (e y):=actual_oldPhysicalErnst_differentiable H Q.o Q.a Q.b Q.ψ y (e y) (e.map_source ys)
   hd Q.aDeriv Q.bDeriv Q.twistDeriv
 have ec:ContinuousAt (e:M→E) y:=(continuousOn_extChartAt y).continuousAt ((isOpen_extChartAt_source y).mem_nhds ys)
 let Φ:=actualPhysicalErnst H Q.a Q.b Q.ψ
 change ContinuousAt Φ y
 have diag:Tendsto (fun v:M=>Φ (e.symm (e v))) (𝓝 y) (𝓝 (Φ (e.symm (e y)))):=
   reg.continuousAt.tendsto.comp ec.tendsto
 rw [ey] at diag
 apply diag.congr'
 filter_upwards [(isOpen_extChartAt_source (I:=STModel) y).mem_nhds ys] with v hv
 change Φ (e.symm (e v))=Φ v
 rw [e.left_inv hv]

private abbrev Tod6FiniteErnstComponents := ℝ × ℂ × ℝ × ℝ

private def tod6FinitePhysicalScale (p:Tod6FiniteErnstComponents):ℝ:=
 Complex.normSq (denominator ((1-p.2.1)/2) (p.1:ℂ)) /
 (1-((1-p.1)/(1+p.1))*(p.2.1.re+p.2.2.1^2+p.2.2.2^2))

private theorem tod6_finite_four_values_have_a_continuous_physical_cube_root
 (p:Tod6FiniteErnstComponents)(hp:0≤p.1)(h:0<tod6FinitePhysicalScale p):
 ContinuousAt (fun q:Tod6FiniteErnstComponents=>(tod6FinitePhysicalScale q)^(1/3:ℝ)) p:=by
 let U:=fun q:Tod6FiniteErnstComponents=>(1-q.2.1)/2
 have Z:ContinuousAt (fun q:Tod6FiniteErnstComponents=>q.2.1) p:=continuousAt_fst.comp continuousAt_snd
 have u:ContinuousAt U p:=((continuousAt_const.sub Z).div_const 2)
 have t:ContinuousAt (fun q:Tod6FiniteErnstComponents=>(q.1:ℂ)) p:=Complex.ofRealCLM.continuous.continuousAt.comp continuousAt_fst
 have numC:ContinuousAt (fun q:Tod6FiniteErnstComponents=>Complex.normSq (denominator (U q) (q.1:ℂ))) p:=by
   have dc:ContinuousAt (fun q:Tod6FiniteErnstComponents=>denominator (U q) (q.1:ℂ)) p:=by
     change ContinuousAt (fun q:Tod6FiniteErnstComponents=>U q+(q.1:ℂ)*(1-U q)) p
     exact u.add (t.mul (continuousAt_const.sub u))
   exact Complex.continuous_normSq.continuousAt.comp dc
 have nz:(1:ℝ)+p.1≠0:=(by linarith only [hp]:0<1+p.1).ne'
 have A:ContinuousAt (fun q:Tod6FiniteErnstComponents=>(1-q.1)/(1+q.1)) p:=
   (continuousAt_const.sub continuousAt_fst).div (continuousAt_const.add continuousAt_fst) nz
 have e:ContinuousAt (fun q:Tod6FiniteErnstComponents=>q.2.2.1) p:=continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)
 have m:ContinuousAt (fun q:Tod6FiniteErnstComponents=>q.2.2.2) p:=continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)
 have f:ContinuousAt (fun q:Tod6FiniteErnstComponents=>q.2.1.re+q.2.2.1^2+q.2.2.2^2) p:=
   ((Complex.continuous_re.continuousAt.comp Z).add (e.pow 2)).add (m.pow 2)
 have den:1-((1-p.1)/(1+p.1))*(p.2.1.re+p.2.2.1^2+p.2.2.2^2)≠0:=by
   intro h0
   have hnot:=h.ne';unfold tod6FinitePhysicalScale at hnot;rw [h0,div_zero] at hnot;exact hnot rfl
 have co:ContinuousAt tod6FinitePhysicalScale p:=numC.div (continuousAt_const.sub (A.mul f)) den
 exact co.rpow_const (Or.inr (by norm_num))

private theorem tod6_product_event_continuity {A B D:Type*}[TopologicalSpace A][TopologicalSpace B][TopologicalSpace D]
 (g:B→D)(t:A)(p:B)(h:ContinuousAt g p):ContinuousAt (fun q:A×B=>g q.2) (t,p):=by
 change Tendsto (fun q:A×B=>g q.2) (𝓝 (t,p)) (𝓝 (g p))
 have proj:Tendsto (Prod.snd:A×B→B) (𝓝 (t,p)) (𝓝 p):=continuous_snd.tendsto (t,p)
 simpa only [Function.comp_def] using h.tendsto.comp proj

private def tod6PhysicalScalars (Q:ActualNormalizedErnstPotentials H)(p:ℝ×M):Tod6FiniteErnstComponents:=
 (p.1,actualPhysicalErnst H Q.a Q.b Q.ψ p.2,Q.a p.2,Q.b p.2)

private theorem tod6_scalar_norm_reconstruction (a b c:ℝ):
 (a-b^2-c^2)+b^2+c^2=a:=by ring

private theorem tod6_physical_positive_room_reading(Q:ActualNormalizedErnstPotentials H)(p:ℝ×M):
 tod6FinitePhysicalScale (tod6PhysicalScalars Q p)=c30rGlobalL Q p.1 p.2:=by
 let f:=c30rOriginalF H p.2
 let e:=Q.a p.2
 let m:=Q.b p.2
 change _ / (1-((1-p.1)/(1+p.1))*((f-e^2-m^2)+e^2+m^2))=_ / (1-((1-p.1)/(1+p.1))*f)
 rw [tod6_scalar_norm_reconstruction]
 rfl

/-- At any positive point the limiting event is in the actual exterior;
the four physical inputs are continuous by their defining equations. -/
theorem c30rTod6_the_original_ADM_normalized_Ernst_cube_root_is_jointly_continuous_at_each_true_positive_finite_material_event
 (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(y:M)(hy:y∈H.outside)
 (positive:0<c30rGlobalL Q s y):
 ContinuousAt (fun p:ℝ×M=>(c30rGlobalL Q p.1 p.2)^(1/3:ℝ)) (s,y):=by
 have ce:ContinuousAt (actualPhysicalErnst H Q.a Q.b Q.ψ) y:=tod6_Ernst_continuous_at_the_actual_exterior_event Q y hy
 have ca:ContinuousAt Q.a y:=(Q.aDeriv y hy).continuousAt
 have cb:ContinuousAt Q.b y:=(Q.bDeriv y hy).continuousAt
 have a₁:ContinuousAt (fun p:ℝ×M=>actualPhysicalErnst H Q.a Q.b Q.ψ p.2) (s,y):=tod6_product_event_continuity (actualPhysicalErnst H Q.a Q.b Q.ψ) s y ce
 have b₁:ContinuousAt (fun p:ℝ×M=>Q.a p.2) (s,y):=tod6_product_event_continuity Q.a s y ca
 have c₁:ContinuousAt (fun p:ℝ×M=>Q.b p.2) (s,y):=tod6_product_event_continuity Q.b s y cb
 have pack:ContinuousAt (tod6PhysicalScalars Q) (s,y):=continuousAt_fst.prodMk (a₁.prodMk (b₁.prodMk c₁))
 have hp:0<tod6FinitePhysicalScale (tod6PhysicalScalars Q (s,y)):=by rw [tod6_physical_positive_room_reading];exact positive
 have outer:=tod6_finite_four_values_have_a_continuous_physical_cube_root (tod6PhysicalScalars Q (s,y)) hs.1 hp
 have result:ContinuousAt (fun p:ℝ×M=>(tod6FinitePhysicalScale (tod6PhysicalScalars Q p))^(1/3:ℝ)) (s,y):=by
   change Tendsto (fun p:ℝ×M=>(tod6FinitePhysicalScale (tod6PhysicalScalars Q p))^(1/3:ℝ)) (𝓝 (s,y)) _
   simpa only [Function.comp_def] using outer.tendsto.comp pack.tendsto
 simpa only [tod6_physical_positive_room_reading] using result

/-- Derivatives of a singular global time chart never enter: the finite
positive writer and its *same signed* smooth metric family furnish all
sixteen coefficient limits along the moving actual sample. -/
theorem c30rTod6_moving_positive_cut_samples_converge_in_all_sixteen_true_sharp_slots_from_the_one_original_signed_material_family
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν:ℝ)(g:ℝ→Cov2)(O:Set E)
 (s:ℕ→ℝ)(s₀:ℝ)(z:ℕ→E)(z₀:E)(sc:Tendsto s atTop (𝓝 s₀))(zc:Tendsto z atTop (𝓝 z₀))
 (os:IsOpen O)(hs:s₀∈Icc (0:ℝ) 1)(sn:∀ᶠ n in atTop,s n∈Icc (0:ℝ) 1)
 (smooth:∀u∈Icc (0:ℝ) 1,∀v∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>g p.1 p.2 i j) (u,v))
 (phys:∀u∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→g u v=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q u) v):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let G:=fun (u:ℝ)=>c30rTod6TrueScaledRegularPull μ ν (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q u))
 F z₀∈O→0<F z₀ 0→0<F z₀ 1→∀i j:Ix4,Tendsto (fun n=>(G (s n)) (z n) i j) atTop (𝓝 ((G s₀) z₀ i j)):=by
 intro F G zo a b i j
 have fv:Tendsto (fun n=>F (z n)) atTop (𝓝 (F z₀)):=F.continuous.continuousAt.tendsto.comp zc
 have sz:Tendsto (fun n=>(s n,F (z n))) atTop (𝓝 (s₀,F z₀)):=sc.prodMk_nhds fv
 have ev:∀ᶠ n in atTop,F (z n)∈O ∧ 0<F (z n) 0 ∧ 0<F (z n) 1:=
   (fv.eventually (os.mem_nhds zo)).and
     ((((axisRead 0).continuous.continuousAt.tendsto.comp fv).eventually (Ioi_mem_nhds a)).and
       (((axisRead 1).continuous.continuousAt.tendsto.comp fv).eventually (Ioi_mem_nhds b)))
 let A:=F (eAxis i)
 let B:=F (eAxis j)
 have signed:Tendsto (fun n=>chartB (g (s n)) (F (z n)) A B) atTop (𝓝 (chartB (g s₀) (F z₀) A B)):=by
   simp_rw [chartB_eval]
   exact tendsto_finsetSum Finset.univ (fun k _=>tendsto_finsetSum Finset.univ (fun l _=>
     (((smooth s₀ hs (F z₀) zo k l).continuousAt.tendsto.comp sz)).mul tendsto_const_nhds))
 have read(u:ℝ)(hu:u∈Icc (0:ℝ) 1)(v:E)(hv:F v∈O)(ha:0<F v 0)(hb:0<F v 1):
     chartB (g u) (F v) A B=G u v i j:=by
   change chartB (g u) (F v) A B=chartB (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q u)) (F v) A B
   simp only [chartB_eval,phys u hu (F v) hv ha hb]
 rw [read s₀ hs z₀ zo a b] at signed
 apply signed.congr'
 filter_upwards [sn,ev] with n hn hv
 exact read (s n) hn (z n) hv.1 hv.2.1 hv.2.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_ADM_normalized_Ernst_cube_root_is_jointly_continuous_at_each_true_positive_finite_material_event
#print axioms EMClassification.C30RSeatEnds.c30rTod6_moving_positive_cut_samples_converge_in_all_sixteen_true_sharp_slots_from_the_one_original_signed_material_family
