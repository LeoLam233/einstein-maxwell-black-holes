import C30RTod6TheSameUncutDegenerateEndOfTheLimitingHorizontalSectionHasItsOwnAllAnglePhysicalRegraphAndEveryGenuineScaledHeightPowerR2
import C30RTod6EveryGenuineTimeMixingEndChartMeasuresTheTrueMeanCurvatureAndRegularNormalOfTheSameUncutFinalSectionInItsOwnPositiveUnits
import C30RTod5OneActualExtremeFixedAlphaRoomChoosesItsAnalyticComparisonWindowAndExactOriginalOrbitBeforeEveryLateFilling
import C30RTod5TheSameExtremeAmbientProductKeepsItsActualPhysicalPullAndEveryLocalJetBeforeTheNativeMaximalityReadR2
namespace EMClassification.Tod4
open Set Filter Function Matrix Metric Topology TopologicalSpace C30RSeatEnds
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

set_option maxHeartbeats 0 in
/-- The height here is that of one actual uncut section, not a sequence of
compact solutions.  The window and the ellipticity floor are chosen before
the scale. Its time-mixed Gaussian and the stationary product are the same
physical writer on that window. -/
theorem c30rTod6_the_actual_zero_parameter_fixed_alpha_regraph_of_the_uncut_horizontal_section_pays_an_original_open_maximal_equation_and_a_uniform_spacelike_reserve_at_every_true_angular_mark
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:Q→ℝ)(gap:∀z∈H.outside,c30rOriginalF H z<1)
    (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(a b l:ℝ)
    (B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e rot l)
    (et:e.target=Ioi a×ˢ(univ:Set C))(h:ℝ×C→ℝ):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:=orientedStationaryTime B.up 1
    ContMDiffOn I₃ CutModel ∞ e.symm e.target→ContMDiff CutModel RModel ∞ u→
    (∀q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H u q))→
    ContMDiffOn I₃ RModel ∞ h (Ioi b×ˢ(univ:Set C))→
    (∀d>b,∀α:C,h (d,α)=σ*u (e.symm (d,rot.eval (-h (d,α)) (B.Φ (α,-(Real.exp (-d)*h (d,α)))))))→
    (∃ε₀>0,∃C₀≥0,∀ε∈Ioo (0:ℝ) ε₀,∀y∈Icc (1/4:ℝ) 4,∀α:C,
      b< -Real.log (ε*y) ∧ |ε*h (-Real.log (ε*y),α)|≤C₀*ε^(1-(1/2:ℝ)))→
    ∀i:C,let k:=chartAt Ω i
      let V₀:=c30rTod5ExtremeRatioOneSpatialFoot (k i)
      let F:=c30rTod5CanonicalTravelSlots
      let X:=fun ε=>originalChargedScaledCorotatingEvent B.J i B.Γ B.Φ ε∘c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
      let w:=fun ε (x:V)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
      let q:=fun ε (z:E)=>e.symm (-Real.log (ε*(F z).2.1),
          rot.eval (-((F z).1/ε)) (B.Φ (k.symm (F z).2.2,-((F z).2.1*(F z).1))))
      let time:=fun ε (z:E)=>σ*((F z).1/ε)
      let Y:=fun ε z=>(N.product (time ε z,q ε z)).val
      let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe 0)
      let K:=fun ε=>restMassActualNativeSpacetimeTensorPull (Y ε) (c30rGlobalSharpTensor Qe 0)
      ∃(O:Opens E)(U:Opens V)(r d₀ m₀ M₀:ℝ),0<r ∧ 0<d₀ ∧ 0<m₀ ∧ 1≤M₀ ∧
        actualAxisRepack.symm (0,V₀)∈O ∧ ball V₀ r⊆U ∧
        (∀ε∈Ioo (0:ℝ) d₀, EqOn (X ε) (Y ε) O ∧ EqOn (G ε) (K ε) O ∧
          c30rTod5GenuineLocalMaximalExtremeRoof (K ε) (w ε) U O) ∧
        ∀tol>0,∃d₁∈Ioo (0:ℝ) d₀,∀ε∈Ioo (0:ℝ) d₁,∀x∈ball V₀ r,
          let j:=actualGraphTiltedRepackImmersion (w ε)
          let P:=actualGraphVerticalPhysicalSlope (w ε)
          let z:=j x;let n:=stationaryGraphNormalCoord (K ε) P z
          z∈O ∧ m₀≤stationaryGraphPressure (K ε) P z ∧
            (c30rGlobalL Qe 0 (Y ε z))^(1/3:ℝ)*|chartB (K ε) z n (B.T i ε z)|<tol ∧
            |chartB (K ε) z n (graphActualTemporalObserver (K ε) (axisRead 0) z)|≤M₀:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ es us law hs read half i k p F X w q time Y G K
  obtain ⟨c,cp,C₀,C₀p,height⟩:=half
  have sig:σ^2=1:=by cases q:B.up <;> norm_num [σ,q,orientedStationaryTime]
  let mod₀:=fun ε:ℝ=>C₀*ε^(1-(1/2:ℝ))
  have van:Tendsto mod₀ (𝓝 0) (𝓝 0):=by
    have ct:Continuous mod₀:=continuous_const.mul (Real.continuous_rpow_const (by norm_num))
    have zz:mod₀ 0=0:=by dsimp only [mod₀];rw [Real.zero_rpow (by norm_num:1-(1/2:ℝ)≠0),mul_zero]
    have at₀:Tendsto mod₀ (𝓝 0) (𝓝 (mod₀ 0)):=ct.continuousAt
    rw [zz] at at₀;exact at₀
  obtain ⟨O,d₁,L₀,L₁,ν,l₁,m,D,H₁,d₁p,L₀p,L₁p,νp,l₁p,mp,Dp,H₁p,pO,Oo,window⟩:=B.raw i
  obtain ⟨U,d₂,d₂p,d₁₂,pU,Udef,physical,r,rp,rU,m₀,m₀p,M₀,M₀p,test⟩:=
    c30rTod5_an_original_extreme_angular_foot_owns_its_whole_true_comparison_room_and_the_exact_unscaled_product_events_for_all_admitted_roofs
      N Qe e B.J B.Γ B.Φ rot a l σ B.η B.R sig B.ηp B.Rp B.boundΓ B.invP B.invΦ B.commute B.flight B.event et i (B.inverseAngle i) B.φS B.rS
      (B.T i) O mod₀ van d₁ L₀ L₁ m l₁ D H₁ ν d₁p L₀p L₁p mp l₁p Dp H₁p νp es Oo pO (by
        intro ε he t ht
        obtain ⟨ds,jet,point⟩:=(window ε he).2 t ht
        refine ⟨ds,jet,?_⟩;intro z hz
        obtain ⟨det,sym,L,tm,clk,ip,ipn,_k,Tt,Tn,Lp,Lb⟩:=point z hz
        exact ⟨det,sym,L,tm,clk,ip,ipn,Tt,Tn,Lp,Lb⟩)
  let d₀:=min d₂ c
  have pos:0<d₀:=lt_min d₂p cp
  have ur:∀x∈U,x 0∈Ioo (1/4:ℝ) 4 ∧ (x 1,x 2)∈k.target:=by
    intro x hx
    have h':x∈(U:Set V):=hx
    rw [Udef] at h';exact h'
  have small(ε:ℝ)(he:ε∈Ioo (0:ℝ) d₀)(x:V)(xu:x∈U):|w ε x|≤mod₀ ε:=
    (height ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩ _ ⟨(ur x xu).1.1.le,(ur x xu).1.2.le⟩ _).2
  have admissible(ε:ℝ)(he:ε∈Ioo (0:ℝ) d₀):
      EqOn (X ε) (Y ε) O ∧ EqOn (G ε) (K ε) O ∧ c30rTod5GenuineLocalMaximalExtremeRoof (K ε) (w ε) U O:=by
    have he₂:ε∈Ioo (0:ℝ) d₂:=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
    have he₁:ε∈Ioo (0:ℝ) d₁:=⟨he.1,he₂.2.trans_le d₁₂⟩
    have event:EqOn (X ε) (Y ε) O:=fun z hz=>(physical ε he₂ z hz).2.2.2.2
    have congrs:=c30rTod5_the_genuine_extreme_event_reread_keeps_the_same_four_metric_all_local_jets_and_the_physical_Killing_column
      (c30rGlobalSharpTensor Qe 0) (X ε) (Y ε) O event (B.T i ε)
    have gk:EqOn (G ε) (K ε) O:=congrs.1
    have rows:=(window ε he₁).2 0 ⟨le_rfl,zero_le_one⟩
    let depth:=fun x:V=>-Real.log (ε*x 0)
    let α:=fun x:V=>k.symm (x 1,x 2)
    let j:=actualGraphTiltedRepackImmersion (w ε)
    have valid(x:V)(hx:x∈U):b<depth x:=(height ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩ _ ⟨(ur x hx).1.1.le,(ur x hx).1.2.le⟩ (α x)).1
    let R(t:Ix3):V→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) t
    have rc:ContDiff ℝ ∞ (fun x:V=>x 0):=(R 0).contDiff
    have zc:ContDiff ℝ ∞ (fun x:V=>(x 1,x 2)):=(R 1).contDiff.prodMk (R 2).contDiff
    have ep(x:V)(hx:x∈U):0<ε*x 0:=mul_pos he.1 ((by norm_num:(0:ℝ)≤1/4).trans_lt (ur x hx).1.1)
    have dc:ContDiffOn ℝ ∞ depth U:=((contDiffOn_const.mul rc.contDiffOn).log (fun x hx=>(ep x hx).ne')).neg
    have dm:ContMDiffOn CutModel RModel ∞ depth U:=contMDiffOn_iff_contDiffOn.mpr dc
    have zm:ContMDiffOn CutModel I₂ ∞ (fun x:V=>(x 1,x 2)) U:=contMDiffOn_iff_contDiffOn.mpr zc.contDiffOn
    have av:ContMDiffOn CutModel I₂ ∞ α U:=(B.inverseAngle i).comp zm (fun x hx=>(ur x hx).2)
    have hh:ContMDiffOn CutModel RModel ∞ (fun x=>h (depth x,α x)) U:=hs.comp (dm.prodMk av) (fun x hx=>⟨valid x hx,mem_univ _⟩)
    have ws:ContDiffOn ℝ ∞ (w ε) U:=contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp hh)
    have id(x:V)(hx:x∈U):time ε (j x)=u (q ε (j x)):=by
      let d:=depth x;let z:=h (d,α x)
      have sl:F (j x)=(w ε x,x 0,(x 1,x 2)):=rfl
      have t:(F (j x)).1=ε*z:=congrArg Prod.fst sl
      have r₁:(F (j x)).2.1=x 0:=congrArg (fun y:ℝ×ℝ×Ω=>y.2.1) sl
      have r₂:(F (j x)).2.2=(x 1,x 2):=congrArg (fun y:ℝ×ℝ×Ω=>y.2.2) sl
      have clk:(F (j x)).1/ε=z:=by rw [t,mul_comm ε z,mul_div_cancel_right₀ _ he.1.ne']
      have rad:Real.exp (-d)=ε*x 0:=by dsimp only [d,depth];rw [neg_neg,Real.exp_log (ep x hx)]
      have ang:x 0*(ε*z)=Real.exp (-d)*z:=by rw [rad];ring
      have qt:q ε (j x)=e.symm (d,rot.eval (-z) (B.Φ (α x,-(Real.exp (-d)*z)))):=by
        dsimp only [q];rw [clk,r₁,r₂,t,ang]
      have zh:z=σ*u (q ε (j x)):=(read d (valid x hx) (α x)).trans (congrArg (fun t=>σ*u t) qt.symm)
      dsimp only [time];rw [clk,zh,←mul_assoc,←pow_two,sig,one_mul]
    refine ⟨event,gk,ws,?_⟩
    intro x hx hj
    have price(z:E)(hz:z∈O):=(rows.2.2 z hz)
    have good(z:E)(oz:z∈O):=(physical ε he₂ z oz)
    have symK(z:E)(oz:z∈O):(K ε z).transpose=K ε z:=by rw [←gk oz];exact (price z oz).2.1
    have detK(z:E)(oz:z∈O):(K ε z).det≠0:=by rw [←gk oz];exact ((price z oz).1.trans_lt (neg_neg_of_pos νp)).ne
    obtain ⟨iso,pp⟩:=(price (j x) hj).2.2.1
    have co:∀v t,chartB (K ε) (j x) v t=graphMinkowskiPair (iso v) (iso t):=fun v t=>by
      have eq:chartB (K ε) (j x) v t=chartB (G ε) (j x) v t:=by
        simp only [chartB_eval];rw [gk hj]
      exact eq.trans (pp v t)
    have tm:chartB (K ε) (j x) (eAxis 0) (eAxis 0)<0:=by
      rw [chartB_axes,←gk hj];exact (price (j x) hj).2.2.2.1.trans_lt (neg_neg_of_pos mp)
    have go:=c30rTod6_the_same_original_uncut_zero_graph_has_its_own_future_normal_and_zero_geometric_trace_in_every_real_time_mixing_end_chart_in_positive_units
      N Qe u gap 1 one_pos (Y ε) (K ε) O (time ε) (q ε) (w ε) x us law hj
      ((ws.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp))
      (fun z oz=>⟨rfl,(good z oz).2.2.1,(good z oz).2.2.2.1⟩)
      (fun z _=>by simp only [one_pow,one_smul];rfl)
      (fun i j=>congrs.2.1 i j (rows.1 i j)) detK symK ⟨iso,co⟩ tm
      ((U.isOpen.eventually_mem hx).mono (fun y hy=>id y hy))
    exact ⟨go.1,go.2.1,go.2.2.2.1,go.2.2.2.2,go.2.2.1⟩
  refine ⟨O,U,r,d₀,m₀,M₀,rp,pos,m₀p,M₀p,pO,rU,admissible,?_⟩
  intro tol tp
  obtain ⟨d₃,hd₃,paid⟩:=test tol tp
  let d₄:=min d₃ (d₀/2)
  have dd:d₄∈Ioo (0:ℝ) d₀:=⟨lt_min hd₃.1 (half_pos pos),(min_le_right _ _).trans_lt (half_lt_self pos)⟩
  refine ⟨d₄,dd,?_⟩
  intro ε hh x hx
  have he:ε∈Ioo (0:ℝ) d₀:=⟨hh.1,hh.2.trans dd.2⟩
  exact paid ε ⟨hh.1,hh.2.trans_le (min_le_left _ _)⟩ 0 ⟨le_rfl,zero_le_one⟩ (w ε) (admissible ε he).2.2 (small ε he) x hx

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_zero_parameter_fixed_alpha_regraph_of_the_uncut_horizontal_section_pays_an_original_open_maximal_equation_and_a_uniform_spacelike_reserve_at_every_true_angular_mark
