import C30RTod6AnActualRecedingCompactResidualSuppliesItsEntireGeometricMaximalEquationAndCanonicalFutureNormalDirectlyAfterTheGenuineLocalTimeMixingAndUnitChange
import C30RTod6TheSameOriginalRecedingMaximalFillingsOnAllLatePhysicalCutsProduceAnActualMeasuredAnnulusForThePositiveHalfGlobalLimit
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

theorem c30rTod6_the_true_unit_timelike_normal_of_any_written_graph_itself_forces_its_induced_Gram_to_be_nonsingular
 (G:Cov2)(h:V→ℝ)(x:V)(hs:DifferentiableAt ℝ h x)
 (m:E)(L:E≃L[ℝ]E)(lor:∀u v,chartB G (actualGraphTiltedRepackImmersion h x) u v=graphMinkowskiPair (L u) (L v))
 (unit:chartB G (actualGraphTiltedRepackImmersion h x) m m= -1)
 (orth:∀v,chartB G (actualGraphTiltedRepackImmersion h x) m (fderiv ℝ (actualGraphTiltedRepackImmersion h) x v)=0):
 IsUnit (actualGraphImmersionNativeH G (actualGraphTiltedRepackImmersion h) x).det:=by
 let j:=actualGraphTiltedRepackImmersion h
 let D:=fderiv ℝ j x
 let B:=chartB G (j x)
 let a:=actualGraphImmersionNativeH G j x
 have bs(u v:E):B u v=B v u:=by rw [lor,lor];simp only [graphMinkowskiPair,mul_comm]
 have inj(v:V)(nz:v≠0):D v≠0:=by
   intro bad;apply nz
   have eq:=congrArg (fun u:E=>(actualAxisRepack u).2) bad
   rw [show D v=actualAxisRepack.symm (fderiv ℝ h x v,v) from actualGraph_same_tilted_repack_immersion_true_differential h x v hs] at eq
   simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero,Prod.snd_zero] using eq
 have positive(v:V)(vn:v≠0):0<B (D v) (D v):=by
   rw [lor]
   exact actualGraph_minkowski_orthogonal_to_unit_timelike_positive (L m) (L (D v))
    ((lor m m).symm.trans unit) ((lor m (D v)).symm.trans (orth v))
    (fun zero=>inj v vn (L.injective (zero.trans L.map_zero.symm)))
 have aq(v:Tangent)(vn:v≠0):0<spinPhysicalQuadratic a v:=by
   let w:V:=WithLp.toLp 2 v
   have nz:w≠0:=fun z=>vn (congrArg (fun t:V=>t.ofLp) z)
   have value:=positive w nz
   have expansion:w=∑i:Ix3,v i•endUnitAxis i:=(sum_smul_endUnitAxis w).symm
   rw [expansion] at value
   simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum] at value
   unfold spinPhysicalQuadratic
   convert value using 1
   apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro k hk
   change B (D (endUnitAxis i)) (D (endUnitAxis k))*v i*v k=v i*(v k*B (D (endUnitAxis k)) (D (endUnitAxis i)))
   rw [bs (D (endUnitAxis k)) (D (endUnitAxis i))];ring
 obtain ⟨coef,dp⟩:=actual_spin_coframe_gram_positive a (fun i k=>bs _ _) aq
 change IsUnit a.det;rw [←coef,Matrix.det_mul,Matrix.det_transpose]
 exact (isUnit_iff_ne_zero.mpr dp.ne').mul (isUnit_iff_ne_zero.mpr dp.ne')

/-- This is a coordinate read, not a receipt for curvature, derivatives of the
new height, or a separately selected observer. The old height is literally that
of the native compact ADM solution; the new graph agrees locally as an event map. -/
structure C30RTod6RealUncutTimeMixingRead {T:Type*}
 [TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(s:ℝ)(old:T→ᵇℝ)(B:Cov2)(h:V→ℝ)(x:V) where
 base:T
 O:Opens V
 inside:(O:Set V)⊆(A.chart base).target
 oldFrame:∀y∈O,∃L:E≃L[ℝ]E,∀a b,chartB (D.metricAt s base) (actualAxisRepack.symm (0,y)) a b=graphMinkowskiPair (L a) (L b)
 F:E→E
 R:V→V
 scale:ℝ
 scale_pos:0<scale
 hit:R x∈O
 reparam:ContDiffAt ℝ ∞ R x
 chartSmooth:ContDiffAt ℝ ∞ F (actualGraphTiltedRepackImmersion (old∘(A.chart base).symm) (R x))
 physical:WrittenIsometryAt (fun z=>scale^2 • D.metricAt s base z) B F (actualGraphTiltedRepackImmersion (old∘(A.chart base).symm) (R x))
 same:actualGraphTiltedRepackImmersion h=ᶠ[𝓝 x](F∘(actualGraphTiltedRepackImmersion (old∘(A.chart base).symm)∘R))

private theorem actualHeightAlreadySmoothFromItsCoordinateRead6 {T:Type*}
 [TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
 {A:ActualSpatialMetricAtlas T}{D:ActualFillingNativeADMAtlas A}{s:ℝ}{old:T→ᵇℝ}{B:Cov2}{h:V→ℝ}{x:V}
 (read:C30RTod6RealUncutTimeMixingRead A D s old B h x)
 (cold:∀q,ContDiffOn ℝ ∞ (old∘(A.chart q).symm) (A.chart q).target):ContDiffAt ℝ ∞ h x:=by
 let a:=read.R x
 let u:V→ℝ:=old∘(A.chart read.base).symm
 let j:=actualGraphTiltedRepackImmersion u
 have ho:ContDiffAt ℝ ∞ u a:=(cold read.base).contDiffAt ((A.chart read.base).open_target.mem_nhds (read.inside read.hit))
 have js:ContDiffAt ℝ ∞ j a:=actualAxisRepack.symm.contDiff.contDiffAt.comp a (ho.prodMk contDiffAt_id)
 have fs:ContDiffAt ℝ ∞ (read.F∘(j∘read.R)) x:=read.chartSmooth.comp x (js.comp x read.reparam)
 have truej:ContDiffAt ℝ ∞ (actualGraphTiltedRepackImmersion h) x:=fs.congr_of_eventuallyEq read.same
 let time:E→ℝ:=fun z=>(actualAxisRepack z).1
 have ts:ContDiff ℝ ∞ time:=contDiff_fst.comp actualAxisRepack.contDiff
 have out:ContDiffAt ℝ ∞ (time∘actualGraphTiltedRepackImmersion h) x:=ts.contDiffAt.comp x truej
 have ev:time∘actualGraphTiltedRepackImmersion h=h:=by
   funext y;change (actualAxisRepack (actualAxisRepack.symm (h y,y))).1=h y
   rw [actualAxisRepack.apply_symm_apply]
 rwa [ev] at out

private theorem sharpMeasuredRealSlice6 (W:Opens (ℝ×E))(s:ℝ)(f:ℝ×E→ℝ)(sm:ContDiffOn ℝ ∞ f W):
 ContDiffOn ℝ ∞ (fun z=>f (s,z)) ((fun z:E=>(s,z))⁻¹'(W:Set (ℝ×E))):=by
 let p:E→ℝ×E:=fun z=>(s,z)
 have ps:ContDiff ℝ ∞ p:=contDiff_const.prodMk contDiff_id
 exact sm.comp ps.contDiffOn (fun _ hz=>hz)

/-- The finite-radius exhaustion need supply only its own compact stationary
solutions, the real charts on their uncut parts and the original Lorentz metric.
The local clock may mix space and time, and the constant physical unit may vary
from patch to patch. The same graphs produce the entire geometric object used by
positive-end compactness, on precisely the supplied domains and with their
canonical conormals. The new heights need no independent regularity input. -/
theorem c30rTod6_the_actual_compact_ADM_exhaustion_and_its_true_local_time_mixing_charts_themselves_generate_the_entire_uncut_geometric_family_with_the_same_domains_and_no_separate_observers
 {T:ℕ→Type*}[∀n,TopologicalSpace (T n)][∀n,T2Space (T n)]
 [∀n,ChartedSpace V (T n)][∀n,IsManifold CutModel ∞ (T n)]
 (A:∀n,ActualSpatialMetricAtlas (T n))(D:∀n,ActualFillingNativeADMAtlas (A n))(s:ℕ→ℝ)(old:∀n,T n→ᵇℝ)
 (cold:∀n q,ContDiffOn ℝ ∞ (old n∘((A n).chart q).symm) ((A n).chart q).target)
 (press:∀n,(D n).pressureAdmissible (s n) (old n))
 (zero:∀n,actualFillingCompactADMPhysicalResidual (A n) (D n) (s n) (old n)=0)
 (G:ℝ→Cov2)(W:Opens (ℝ×E))(gS:∀i k:Ix4,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i k) W)
 (gd:∀q∈W,(G q.1 q.2).det<0)(sy:∀q∈W,(G q.1 q.2).transpose=G q.1 q.2)
 (lor:∀q∈W,∃L:E≃L[ℝ]E,∀a b,chartB (G q.1) q.2 a b=graphMinkowskiPair (L a) (L b))
 (h:ℕ→V→ℝ)(O:ℕ→Opens V)(evt:∀n,MapsTo (fun x=>(s n,actualGraphTiltedRepackImmersion (h n) x)) (O n) W)
 (axis:∀n,∀x∈O n,chartB (G (s n)) (actualGraphTiltedRepackImmersion (h n) x) (eAxis 0) (eAxis 0)<0)
 (reads:∀n,∀x∈O n,Nonempty (C30RTod6RealUncutTimeMixingRead (A n) (D n) (s n) (old n) (G (s n)) (h n) x)):
 ∃K:C30RTod6OriginalUncutPhysicalFillingGeometry G s h,K.space=(W:Set (ℝ×E)) ∧
 K.uncut=(fun n=>(O n:Set V)) ∧ K.observer=(fun n=>stationaryGraphNormalCoord (G (s n)) (actualGraphVerticalPhysicalSlope (h n))∘actualGraphTiltedRepackImmersion (h n)):=by
 classical
 let j(n:ℕ):=actualGraphTiltedRepackImmersion (h n)
 let p(n:ℕ):=actualGraphVerticalPhysicalSlope (h n)
 let N(n:ℕ):=stationaryGraphNormalCoord (G (s n)) (p n)∘j n
 let Wn(n:ℕ):Opens E:=⟨(fun z:E=>(s n,z))⁻¹'(W:Set (ℝ×E)),W.isOpen.preimage (continuous_const.prodMk continuous_id)⟩
 have sc(n:ℕ)(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>G (s n) z i k) (Wn n):=
   sharpMeasuredRealSlice6 W (s n) (fun q:ℝ×E=>G q.1 q.2 i k) (gS i k)
 have hsm(n:ℕ):ContDiffOn ℝ ∞ (h n) (O n):=fun x hx=>(actualHeightAlreadySmoothFromItsCoordinateRead6 (Classical.choice (reads n x hx)) (cold n)).contDiffWithinAt
 have core(n:ℕ)(x:V)(hx:x∈O n):
   0<stationaryGraphPressure (G (s n)) (p n) (j n x) ∧
   IsUnit (actualGraphImmersionNativeH (G (s n)) (j n) x).det ∧
   chartB (G (s n)) (j n x) (N n x) (N n x)= -1 ∧ chartB (G (s n)) (j n x) (N n x) (eAxis 0)<0 ∧
   (∀v,chartB (G (s n)) (j n x) (N n x) (fderiv ℝ (j n) x v)=0) ∧ actualGraphImmersionMaximalGauge (G (s n)) (j n) (N n) x=0:=by
   let r:=Classical.choice (reads n x hx)
   have hs:DifferentiableAt ℝ (h n) x:=((hsm n).contDiffAt ((O n).isOpen.mem_nhds hx)).differentiableAt (by simp)
   obtain ⟨L,l⟩:=lor (s n,j n x) (evt n hx)
   obtain ⟨pt,un,fu,orth,curv⟩:=c30rTod6_the_genuine_compact_ADM_residual_supplies_its_regular_future_normal_and_zero_geometric_trace_after_its_actual_local_time_mixing_reread_in_any_positive_metric_units
     (A n) (D n) (s n) r.base (old n) (cold n) (press n) (zero n) r.O r.inside r.oldFrame
     (G (s n)) (Wn n) (sc n) (fun z hz=>(gd (s n,z) hz).ne) (fun z hz=>sy (s n,z) hz)
     r.F r.R (h n) r.scale r.scale_pos x (r.reparam.of_le (by simp)) hs r.hit
     (evt n hx) r.physical r.same ⟨L,l⟩ (axis n x hx)
   exact ⟨pt,c30rTod6_the_true_unit_timelike_normal_of_any_written_graph_itself_forces_its_induced_Gram_to_be_nonsingular
     (G (s n)) (h n) x hs (N n x) L l un orth,un,fu,orth,curv⟩
 have ns(n:ℕ):ContDiffOn ℝ ∞ (N n) (O n):=
   c30rTod5_the_actual_positive_pressure_along_the_same_tilted_graph_makes_its_exact_written_normal_smooth
     (G (s n)) (h n) (O n) (Wn n) (O n).isOpen (hsm n) (sc n) (fun z hz=>(gd (s n,z) hz).ne)
     (fun _ hx=>evt n hx) (fun x hx=>(core n x hx).1)
 let fam:C30RTod6OriginalUncutPhysicalFillingGeometry G s h:=
   {space:=W,openSpace:=W.isOpen,smooth:=gS,det:=gd,sym:=sy,lor:=lor,
    uncut:=fun n=>O n,openUncut:=fun n=>(O n).isOpen,observer:=N,event:=evt,graphS:=hsm,obsS:=ns,
    intrinsic:=fun n x hx=>⟨(core n x hx).2.1,(core n x hx).2.2.1,(core n x hx).2.2.2.2.1,(core n x hx).2.2.2.1,(core n x hx).2.2.2.2.2⟩}
 exact ⟨fam,rfl,rfl,rfl⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_unit_timelike_normal_of_any_written_graph_itself_forces_its_induced_Gram_to_be_nonsingular
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_compact_ADM_exhaustion_and_its_true_local_time_mixing_charts_themselves_generate_the_entire_uncut_geometric_family_with_the_same_domains_and_no_separate_observers
