import C30RTod5TheFixedOriginalExtremeRoomControlsAllOfItsAdmittedSmallMaximalRoofsWithoutChoosingTheLateNativeFamilyR2
import C30RTod5TheActualExtremeFixedAlphaSpacetimeRoomAlreadyHasItsSmoothOriginalStationaryProductWithTheExactScaledClockBeforeSelectingAnyRoofR2
import C30RTod5TheTrueFixedAlphaSpatialComparisonBallReceivesAnActualOpenNeighborhoodOfItsOwnOriginalAngularFootR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Metric Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
    [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The true Gaussian window, exact stationary time and same original orbit
are chosen before all late fillings. The times of the two readings agree
on the whole open room. The resulting local estimate is uniform even
when the canonical parameter, the native double and the actual roof vary. -/
theorem c30rTod5_an_original_extreme_angular_foot_owns_its_whole_true_comparison_room_and_the_exact_unscaled_product_events_for_all_admitted_roofs
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
    (b l σ η A:ℝ)(ss:σ^2=1)(ηp:0<η)(Ap:0<A)(screen:∀y,0<Γ y ∧ Γ y≤A)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (tar:e.target=Ioi b×ˢ(univ:Set C))
    (i:C)(as:ContMDiffOn I₂ I₂ ∞ (chartAt Ω i).symm (chartAt Ω i).target)
    (φS:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (pS:ContMDiff I₃ I₂ ∞ (fun q:ℝ×C=>P.eval q.1 q.2))
    (T:ℝ→E→E)(O:Opens E)(height:ℝ→ℝ)(small:Tendsto height (𝓝 0) (𝓝 0))
    (d B B₁ m l₁ D L ν:ℝ)(dp:0<d)(B0:0≤B)(B₁0:0≤B₁)(mp:0<m)(lp:0<l₁)(D0:0≤D)(L1:1≤L)(νp:0<ν):
    letI:=H.actualOrbitChartedSpace
    let a:=chartAt Ω i
    let F:=c30rTod5CanonicalTravelSlots
    let p:=c30rTod5ExtremeRatioOneSpatialFoot (a i)
    let X:=fun ε=>originalChargedScaledCorotatingEvent J i Γ Φ ε∘c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
    let u:=fun ε (z:E)=>σ*((F z).1/ε)
    let v:=fun ε (z:E)=>P.eval (-((F z).1/ε)) (Φ (a.symm (F z).2.2,-((F z).2.1*(F z).1)))
    let dep:=fun ε (z:E)=> -Real.log (ε*(F z).2.1)
    let q:=fun ε (z:E)=>e.symm (dep ε z,v ε z)
    let Y:=fun ε z=>(N.product (u ε z,q ε z)).val
    let G:=fun ε s=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s)
    let K:=fun ε s=>restMassActualNativeSpacetimeTensorPull (Y ε) (c30rGlobalSharpTensor Qe s)
    ContMDiffOn I₃ CutModel ∞ e.symm e.target→
    (O:Set E)⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1)∩(axisRead 1) ⁻¹' Ioo (1/4:ℝ) 4→
    actualAxisRepack.symm (0,p)∈O→
    (∀ε∈Ioo (0:ℝ) d,∀s∈Icc (0:ℝ) 1,
      (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε s z i j) O) ∧
      (∀i j:Ix4,∀k:ℕ,k≤2→∀z∈O,‖iteratedFDeriv ℝ k (fun w=>G ε s w i j) z‖≤B) ∧
      ∀z∈O,(G ε s z).det≤ -ν ∧ (G ε s z).transpose=G ε s z ∧
        (∃L:E≃L[ℝ]E,∀v w,chartB (G ε s) z v w=graphMinkowskiPair (L v) (L w)) ∧
        G ε s z 0 0≤ -m ∧ l₁≤graphActualClockSquare (G ε s) (axisRead 0) z ∧
        graphMatrixPrice (G ε s z)⁻¹ B₁ ∧ ‖(G ε s z)⁻¹‖≤B₁ ∧
        |T ε z 0|≤ε ∧ ‖T ε z‖≤D ∧ 0<c30rGlobalL Qe s (X ε z) ∧
        (c30rGlobalL Qe s (X ε z))^(1/3:ℝ)≤L)→
    ∃(U:Opens V)(δ:ℝ),0<δ ∧ δ≤d ∧ p∈U ∧
      (U:Set V)={x:V|x 0∈Ioo (1/4:ℝ) 4 ∧ (x 1,x 2)∈a.target} ∧
      (∀ε∈Ioo (0:ℝ) δ,∀z∈O,q ε z∈e.source ∧ e (q ε z)=(dep ε z,v ε z) ∧
         ContDiffAt ℝ ∞ (u ε) z ∧ ContMDiffAt NativeSpaceTimeModel CutModel ∞ (q ε) z ∧ X ε z=Y ε z) ∧
      ∃r>0,ball p r⊆U ∧ ∃m₀>0,∃M₀≥1,∀tol>0,∃η'∈Ioo (0:ℝ) δ,
        ∀ε∈Ioo (0:ℝ) η',∀s∈Icc (0:ℝ) 1,∀h:V→ℝ,
        c30rTod5GenuineLocalMaximalExtremeRoof (K ε s) h U O→(∀x∈U,|h x|≤height ε)→
        let j:=actualGraphTiltedRepackImmersion h
        let P:=actualGraphVerticalPhysicalSlope h
        let n:=stationaryGraphNormalCoord (K ε s) P∘j
        ∀x∈ball p r,j x∈O ∧ m₀≤stationaryGraphPressure (K ε s) P (j x) ∧
          (c30rGlobalL Qe s (Y ε (j x)))^(1/3:ℝ)*|chartB (K ε s) (j x) (n x) (T ε (j x))|<tol ∧
          |chartB (K ε s) (j x) (n x) (graphActualTemporalObserver (K ε s) (axisRead 0) (j x))|≤M₀:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro a F p X u v dep q Y G K es Oo pO data
  let pr (i:Ix3):V→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) i
  let coord:V→L[ℝ]ℝ×Ω:=(pr 0).prod ((pr 1).prod (pr 2))
  let U:Opens V:=⟨coord ⁻¹' (Ioo (1/4:ℝ) 4×ˢa.target),
    (isOpen_Ioo.prod a.open_target).preimage coord.continuous⟩
  have pU:p∈U:=by
    have h:=c30rTod5_the_ratio_one_spatial_foot_reads_the_original_radial_and_angular_columns (a i)
    change p 0∈Ioo (1/4:ℝ) 4 ∧ (p 1,p 2)∈a.target
    rw [h.1,h.2]
    exact ⟨by norm_num,a.map_source (mem_chart_source Ω i)⟩
  let δ:=min d (min (Real.exp (-max b l)/4) (η/(4*A)))
  have δp:0<δ:=lt_min dp (lt_min (by positivity) (div_pos ηp (by positivity)))
  have original(ε:ℝ)(ep:ε∈Ioo (0:ℝ) δ)(z:E)(zo:z∈O):
      q ε z∈e.source ∧ e (q ε z)=(dep ε z,v ε z) ∧ ContDiffAt ℝ ∞ (u ε) z ∧
      ContMDiffAt NativeSpaceTimeModel CutModel ∞ (q ε) z ∧ X ε z=Y ε z:=by
    have oz:=Oo zo
    let r:=ε*(F z).2.1
    have x:(F z).2.1∈Ioo (1/4:ℝ) 4:=oz.2
    have rp:0<r:=mul_pos ep.1 ((by norm_num : (0:ℝ)≤1/4).trans_lt x.1)
    have r4:r≤ε*4:=mul_le_mul_of_nonneg_left x.2.le ep.1.le
    have er:ε<Real.exp (-max b l)/4:=ep.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have grow:r<Real.exp (-max b l):=r4.trans_lt ((lt_div_iff₀ (by norm_num : (0:ℝ)<4)).mp er)
    have deep:max b l<dep ε z:=by
      have h:=Real.log_lt_log rp grow
      rw [Real.log_exp] at h
      change max b l< -Real.log r
      linarith only [h]
    have eg:ε<η/(4*A):=ep.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have mat:Γ (v ε z)*r∈Ioo (0:ℝ) η:=by
      refine ⟨mul_pos (screen _).1 rp,?_⟩
      calc
        Γ (v ε z)*r≤A*(ε*4):=mul_le_mul (screen _).2 r4 rp.le Ap.le
        _=ε*(4*A):=by ring
        _<η:=(lt_div_iff₀ (by positivity)).mp eg
    exact c30rTod5_the_true_unmodified_extreme_fixed_alpha_ambient_writer_already_has_its_exact_original_product_clock_and_smooth_orbit_on_the_whole_open_room
      N e J Γ Φ P b l σ η ε ep.1 ss invP invΦ comm flight event tar i as φS pS es z oz.1 rp deep mat
  refine ⟨U,δ,δp,min_le_left _ _,pU,rfl,original,?_⟩
  exact c30rTod5_one_original_fixed_alpha_room_with_a_vanishing_height_modulus_pays_the_physical_comparison_price_of_every_admitted_maximal_roof
    Qe X Y T U p pU O pO height small δ B B₁ m l₁ D L ν δp B0 B₁0 mp lp D0 L1 νp
    (fun ε ep z zo=>(original ε ep z zo).2.2.2.2)
    (fun ε ep=>data ε ⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_an_original_extreme_angular_foot_owns_its_whole_true_comparison_room_and_the_exact_unscaled_product_events_for_all_admitted_roofs
