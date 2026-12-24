import C30RTod6TheSameSolvedPositiveFillingObeysItsFullMaximalEquationInTheActualNormalizedRindlerFourMetricOfItsOwnReconstructedCorotatingRoof
import C30RTod6TheUncutSpatialChartsOfTheRealCompactADMExhaustionGenerateOneGeometricRecedingFamilyWithItsOwnSmoothObserverAfterPhysicalTimeMixing
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Metric Matrix ContinuousLinearMap TopologicalSpace ClassificationInput WedgeEdge Tod3.SpinClifford Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinWeak Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

private theorem c30rTod6_scalar_on_a_true_parameter_slice
 (F:ℝ×E→ℝ)(t:ℝ)(W:Set (ℝ×E))(D:Set E)
 (maps:∀z∈D,(t,z)∈W)(smooth:ContDiffOn ℝ ∞ F W):
 ContDiffOn ℝ ∞ (fun z:E=>F (t,z)) D:=by
 let pair:E→ℝ×E:=fun z=>(t,z)
 have ps:ContDiff ℝ ∞ pair:=contDiff_const.prodMk contDiff_id
 have inside:MapsTo pair D W:=maps
 change ContDiffOn ℝ ∞ (F ∘ pair) D
 exact smooth.comp ps.contDiffOn inside

/-- The compact manifolds and the native solves may vary with the cut.  The global time root on each retained annulus is tied to one fixed material coordinate map. Its metric relation is proved from equality of the spacetime events on the true positive side, not supplied as a family of pointwise isometries. The actual set on which positive compactness can use the graph and its canonical normal is returned explicitly. -/
theorem c30rTod6_the_actual_receding_native_compact_zeros_on_their_own_original_positive_material_windows_generate_the_full_geometric_family_on_their_true_event_domains_without_a_given_isometry_or_an_observer
 {T:ℕ→Type*}[∀n,TopologicalSpace (T n)][∀n,T2Space (T n)][∀n,ChartedSpace V (T n)][∀n,IsManifold CutModel ∞ (T n)]
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (A:∀n,ActualSpatialMetricAtlas (T n))(D:∀n,ActualFillingNativeADMAtlas (A n))(P:∀n,OpenPartialHomeomorph Q (T n))
 (s ν:ℕ→ℝ)(u:∀n,T n→ᵇℝ)(regular:∀n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)
 (adm:∀n,(D n).pressureAdmissible (ν n) (u n))(zero:∀n,actualFillingCompactADMPhysicalResidual (A n) (D n) (ν n) (u n)=0)
 (nativeLor:∀n p y,y∈((A n).chart p).target→∃L:E≃L[ℝ]E,∀v w,chartB ((D n).metricAt (ν n) p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))
 (X:E→M)(μ η κ ε:ℝ)(ep:0<ε)(a:Ω)(B:Opens (ℝ×E))(V₀:Opens E)(U:ℕ→Opens V)
 (time:E→ℝ)(q:V×ℝ→Q)(h:ℕ→V→ℝ)(hs:∀n,ContDiffOn ℝ ∞ (h n) (U n)):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let G:=fun t:ℝ=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe t) μ η κ ε a
 let π:=fun z:E=>(actualAxisRepack z).2
 let σ:=fun z:E=>(actualAxisRepack z).1
 let b:=fun z:E=>q (π z,σ z)
 let f:=fun z:E=>c30rTod5LiftArmScreen a+ε • actualTwoRatioRindlerShape μ η κ z
 let j:=fun n:ℕ=>actualGraphTiltedRepackImmersion (h n)
 (∀z∈V₀,MDifferentiableAt STModel STModel X (f z) ∧ (N.product (time z,b z)).val=X (f z))→
 (∀n p y,p∈(P n).source→y∈(P n).source→y∈(extChartAt CutModel p).source→let k:=extChartAt CutModel p
     P n y∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n y)=k y ∧ ∀t:ℝ,
     (D n).metricAt (ν n) (P n p) (actualAxisRepack.symm (t,k y))=
        c30rGSharpFromOriginal N Qe p (s n) (actualAxisRepack.symm (t,k y)))→
 (∀z∈V₀,ContDiffAt ℝ ∞ time z)→
 (∀n,∀x∈U n,∀t:ℝ,q (x,t)∈(P n).source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (x,t))→
 (∀n,∀x∈U n,time (j n x)=u n (P n (b (j n x))))→
 (∀i k,ContDiffOn ℝ ∞ (fun z:ℝ×E=>G z.1 z.2 i k) B)→
 (∀z∈B,(G z.1 z.2).det<0 ∧ (G z.1 z.2).transpose=G z.1 z.2 ∧
      ∃L:E≃L[ℝ]E,∀v w,chartB (G z.1) z.2 v w=graphMinkowskiPair (L v) (L w))→
 ∃F:C30RTod6OriginalUncutPhysicalFillingGeometry G s h,F.space=(B:Set (ℝ×E)) ∧
  (∀n x,x∈F.uncut n ↔ x∈U n ∧ j n x∈V₀ ∧ (s n,j n x)∈B ∧ G (s n) (j n x) 0 0<0) ∧
  F.observer=(fun n=>stationaryGraphNormalCoord (G (s n)) (actualGraphVerticalPhysicalSlope (h n))∘j n):=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro G π σ b f j physical reg timeS qp hit gs metrics
 have πs:ContDiff ℝ ∞ π:=contDiff_snd.comp actualAxisRepack.contDiff
 have σs:ContDiff ℝ ∞ σ:=contDiff_fst.comp actualAxisRepack.contDiff
 let W(n:ℕ):Opens E:=⟨(fun z:E=>(s n,z)) ⁻¹' (B:Set (ℝ×E)),B.isOpen.preimage (continuous_const.prodMk continuous_id)⟩
 have slot(n:ℕ)(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>G (s n) z i k) (W n):=by
   exact c30rTod6_scalar_on_a_true_parameter_slice (fun z:ℝ×E=>G z.1 z.2 i k) (s n) (B:Set (ℝ×E)) (W n:Set E) (fun _ hz=>hz) (gs i k)
 let H₄(n:ℕ):Opens E:=⟨((V₀:Set E)∩(W n:Set E))∩π ⁻¹'(U n:Set V),(V₀.isOpen.inter (W n).isOpen).inter ((U n).isOpen.preimage πs.continuous)⟩
 let Tpos(n:ℕ):Opens E:=⟨(W n:Set E)∩(fun z=>G (s n) z 0 0)⁻¹'Iio (0:ℝ),(slot n 0 0).continuousOn.isOpen_inter_preimage (W n).isOpen isOpen_Iio⟩
 have js(n:ℕ):ContDiffOn ℝ ∞ (j n) (U n):=actualAxisRepack.symm.contDiff.comp_contDiffOn ((hs n).prodMk contDiffOn_id)
 let O(n:ℕ):Opens V:=⟨(U n:Set V)∩(j n)⁻¹'((V₀:Set E)∩(Tpos n:Set E)),(js n).continuousOn.isOpen_inter_preimage (U n).isOpen (V₀.isOpen.inter (Tpos n).isOpen)⟩
 let p(n:ℕ):=actualGraphVerticalPhysicalSlope (h n)
 let norm(n:ℕ):V→E:=stationaryGraphNormalCoord (G (s n)) (p n)∘j n
 have πj(n:ℕ)(x:V):π (j n x)=x:=by change (actualAxisRepack (actualAxisRepack.symm ((h n) x,x))).2=x;rw [actualAxisRepack.apply_symm_apply]
 have openNorm(n:ℕ)(x:V)(hx:x∈O n):
   0<stationaryGraphPressure (G (s n)) (p n) (j n x) ∧
   chartB (G (s n)) (j n x) (norm n x) (norm n x)= -1 ∧ chartB (G (s n)) (j n x) (norm n x) (eAxis 0)<0 ∧
   (∀v,chartB (G (s n)) (j n x) (norm n x) (fderiv ℝ (j n) x v)=0) ∧ actualGraphImmersionMaximalGauge (G (s n)) (j n) (norm n) x=0:=by
   have inbox:j n x∈H₄ n:=⟨⟨hx.2.1,hx.2.2.1⟩,show π (j n x)∈U n from (πj n x).symm ▸ hx.1⟩
   have timeP:chartB (G (s n)) (j n x) (eAxis 0) (eAxis 0)<0:=by
     rw [chartB_eval];simpa [eAxis] using (show G (s n) (j n x) 0 0<0 from hx.2.2.2)
   apply c30rTod6_the_same_true_compact_zero_measured_in_its_original_positive_Rindler_four_tensor_has_its_own_future_normal_its_full_positive_pressure_and_its_physical_maximal_law
      N Qe (A n) (D n) (P n) (s n) (ν n) (u n) (regular n) (adm n) (zero n) (nativeLor n)
      X μ η κ ε ep a (H₄ n) time b (U n) (h n) (hs n) _ (reg n) _ _ _ (hit n) x hx.1 inbox timeP
   · exact fun z hz=>physical z hz.1.1
   · intro z hz
     have pair:=qp n (π z) hz.2 (σ z)
     have pmd:ContMDiffAt STModel 𝓘(ℝ,V×ℝ) ∞ (fun a:E=>(π a,σ a)) z:=contMDiffAt_iff_contDiffAt.mpr (πs.prodMk σs).contDiffAt
     exact ⟨pair.1,timeS z hz.1.1,ContMDiffAt.comp (I:=STModel) (I':=𝓘(ℝ,V×ℝ)) (I'':=CutModel) (f:=fun a:E=>(π a,σ a)) (g:=q) z pair.2 pmd⟩
   · exact fun i k=>(slot n i k).mono (fun _ hz=>hz.1.2)
   · intro z hz
     have m:=metrics (s n,z) hz.1.2
     exact ⟨isUnit_iff_ne_zero.mpr m.1.ne,m.2⟩
 have hsm(n:ℕ):ContDiffOn ℝ ∞ (h n) (O n):=(hs n).mono inter_subset_left
 have observe(n:ℕ):ContDiffOn ℝ ∞ (norm n) (O n):=c30rTod5_the_actual_positive_pressure_along_the_same_tilted_graph_makes_its_exact_written_normal_smooth
      (G (s n)) (h n) (O n) (W n) (O n).isOpen (hsm n) (slot n) (fun z hz=>(metrics (s n,z) hz).1.ne)
      (fun x hx=>hx.2.2.1) (fun x hx=>(openNorm n x hx).1)
 let F:C30RTod6OriginalUncutPhysicalFillingGeometry G s h:=
   {space:=B,openSpace:=B.isOpen,smooth:=gs,det:=fun z hz=>(metrics z hz).1,sym:=fun z hz=>(metrics z hz).2.1,lor:=fun z hz=>(metrics z hz).2.2,
    uncut:=fun n=>O n,openUncut:=fun n=>(O n).isOpen,observer:=norm,event:=fun n x hx=>hx.2.2.1,graphS:=hsm,obsS:=observe,
    intrinsic:=by
     intro n x hx g j' v
     obtain ⟨pr,un,fut,orth,trace⟩:=openNorm n x hx
     obtain ⟨L,meas⟩:=(metrics (s n,j n x) hx.2.2.1).2.2
     have dx:DifferentiableAt ℝ (h n) x:=((hsm n).contDiffAt ((O n).isOpen.mem_nhds hx)).differentiableAt (by simp)
     exact ⟨c30rTod6_the_true_unit_timelike_normal_of_any_written_graph_itself_forces_its_induced_Gram_to_be_nonsingular (G (s n)) (h n) x dx (norm n x) L meas un orth,un,orth,fut,trace⟩}
 exact ⟨F,rfl,fun n x=>Iff.rfl,rfl⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_receding_native_compact_zeros_on_their_own_original_positive_material_windows_generate_the_full_geometric_family_on_their_true_event_domains_without_a_given_isometry_or_an_observer
