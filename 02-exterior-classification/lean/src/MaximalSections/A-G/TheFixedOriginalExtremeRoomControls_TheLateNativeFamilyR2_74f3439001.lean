import C30RTod5TheActualFixedAlphaGaussianAndItsLiteralStationaryRereadGiveTheSameTrueExtremeComparisonWindowR2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}

def c30rTod5GenuineLocalMaximalExtremeRoof (G:Cov2)(h:V→ℝ)(U:Set V)(W:Set E):Prop:=
  let j:=actualGraphTiltedRepackImmersion h
  let P:=actualGraphVerticalPhysicalSlope h
  let n:=stationaryGraphNormalCoord G P∘j
  ContDiffOn ℝ ∞ h U ∧
  ∀x∈U,j x∈W→
    0<stationaryGraphPressure G P (j x) ∧ chartB G (j x) (n x) (n x)= -1 ∧
    (∀v,chartB G (j x) (n x) (fderiv ℝ j x v)=0) ∧
    actualGraphImmersionMaximalGauge G j n x=0 ∧ chartB G (j x) (n x) (eAxis 0)<0

set_option maxHeartbeats 0 in
/-- The quantifier over actual small roofs is outside every choice of native
filling. Different closed positive bands and late truncations may supply
different roofs, but the small scale, pressure reserve and measured angle
are chosen on the same actual room before asking for any such solution. -/
theorem c30rTod5_one_original_fixed_alpha_room_with_a_vanishing_height_modulus_pays_the_physical_comparison_price_of_every_admitted_maximal_roof
    (Qe:ActualNormalizedErnstPotentials H)(X Y:ℝ→E→M)(T:ℝ→E→E)(U:TopologicalSpace.Opens V)(p:V)(hp:p∈U)
    (W:TopologicalSpace.Opens E)(pW:actualAxisRepack.symm (0,p)∈W)(height:ℝ→ℝ)(small:Tendsto height (𝓝 0) (𝓝 0))
    (η B A m l D C ν:ℝ)(ηp:0<η)(B0:0≤B)(A0:0≤A)(mp:0<m)(lp:0<l)(D0:0≤D)(C1:1≤C)(νp:0<ν):
    let G:=fun ε s=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s)
    let K:=fun ε s=>restMassActualNativeSpacetimeTensorPull (Y ε) (c30rGlobalSharpTensor Qe s)
    (∀ε∈Ioo (0:ℝ) η,EqOn (X ε) (Y ε) W)→
    (∀ε∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,
      (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε s z i j) W) ∧
      (∀i j:Ix4,∀k:ℕ,k≤2→∀z∈W,‖iteratedFDeriv ℝ k (fun w=>G ε s w i j) z‖≤B) ∧
      ∀z∈W,(G ε s z).det≤ -ν ∧ (G ε s z).transpose=G ε s z ∧
        (∃L:E≃L[ℝ]E,∀v w,chartB (G ε s) z v w=graphMinkowskiPair (L v) (L w)) ∧
        G ε s z 0 0≤ -m ∧ l≤graphActualClockSquare (G ε s) (axisRead 0) z ∧
        graphMatrixPrice (G ε s z)⁻¹ A ∧ ‖(G ε s z)⁻¹‖≤A ∧
        |T ε z 0|≤ε ∧ ‖T ε z‖≤D ∧ 0<c30rGlobalL Qe s (X ε z) ∧
        (c30rGlobalL Qe s (X ε z))^(1/3:ℝ)≤C)→
    ∃r>0,ball p r⊆U ∧ ∃m₀>0,∃M₀≥1,∀tol>0,∃η'∈Ioo (0:ℝ) η,
      ∀ε∈Ioo (0:ℝ) η',∀s∈Icc (0:ℝ) 1,∀h:V→ℝ,
        c30rTod5GenuineLocalMaximalExtremeRoof (K ε s) h U W→
        (∀x∈U,|h x|≤height ε)→
      let j:=actualGraphTiltedRepackImmersion h
      let P:=actualGraphVerticalPhysicalSlope h
      let n:=stationaryGraphNormalCoord (K ε s) P∘j
      ∀x∈ball p r,j x∈W ∧ m₀≤stationaryGraphPressure (K ε s) P (j x) ∧
        (c30rGlobalL Qe s (Y ε (j x)))^(1/3:ℝ)*|chartB (K ε s) (j x) (n x) (T ε (j x))|<tol ∧
        |chartB (K ε s) (j x) (n x) (graphActualTemporalObserver (K ε s) (axisRead 0) (j x))|≤M₀:=by
  intro G K events data
  let Good (e:ℝ×ℝ×(V→ℝ)):Prop:=
    (e.1∈Ioo (0:ℝ) η ∧ e.2.1∈Icc (0:ℝ) 1) ∧
    c30rTod5GenuineLocalMaximalExtremeRoof (K e.1 e.2.1) e.2.2 U W ∧
    ∀x∈U,|e.2.2 x|≤height e.1
  let I:Type:={e:ℝ×ℝ×(V→ℝ)//Good e}
  let ε:I→ℝ:=fun e=>e.val.1
  let s:I→ℝ:=fun e=>e.val.2.1
  let v:I→V→ℝ:=fun e=>e.val.2.2
  let j:=fun e:I=>actualGraphTiltedRepackImmersion (v e)
  let P:=fun e:I=>actualGraphVerticalPhysicalSlope (v e)
  let n:=fun e:I=>stationaryGraphNormalCoord (K (ε e) (s e)) (P e)∘j e
  let L:=fun (e:I) z=>(c30rGlobalL Qe (s e) (Y (ε e) z))^(1/3:ℝ)
  let read:=fun (e:I) x=>L e (j e x)*chartB (K (ε e) (s e)) (j e x) (n e x) (T (ε e) (j e x))
  have exactL(e:I)(x:V)(hx:j e x∈W):|read e x|=L e (j e x)*|chartB (K (ε e) (s e)) (j e x) (n e x) (T (ε e) (j e x))|:=by
    have same:=events (ε e) e.property.1.1 hx
    have Lpos:0<c30rGlobalL Qe (s e) (Y (ε e) (j e x)):=by
      rw [←same]
      exact ((data (ε e) e.property.1.1 (s e) e.property.1.2).2.2 (j e x) hx).2.2.2.2.2.2.2.2.2.1
    dsimp only [read]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg Lpos.le _)]
  obtain ⟨r,rp,ru,m₀,m₀p,M₀,M₀p,settled⟩:=
    c30rTod5_the_true_gaussian_two_jet_and_temporal_prices_pass_to_every_exact_stationary_read_of_the_same_extreme_root_family
      Qe ε s X (fun e=>Y (ε e)) T v read U p hp W pW η B A m l D C ν B0 A0 mp lp D0 C1 νp
      (fun e=>e.property.1) (fun e=>events (ε e) e.property.1.1) (by
        intro a aa b bb
        obtain ⟨f,g,k⟩:=data a aa b bb
        refine ⟨f,g,?_⟩
        intro z hz
        obtain ⟨v,t,l,b,c,i,j,n,m,L,Q⟩:=k z hz
        exact ⟨v,t,l,b,c,i,j,n,m,L.le,Q⟩)
      (fun e=>e.property.2.1.1)
      (fun e=>e.property.2.1.2)
      (fun e x _ hz _=>exactL e x hz) (by
        intro a ap
        have nh:{ε:ℝ|height ε<a}∈𝓝 0:=small.eventually (gt_mem_nhds ap)
        obtain ⟨b,bp,inside⟩:=Metric.mem_nhds_iff.mp nh
        refine ⟨b,bp,?_⟩
        intro e ee x hx
        have ex:ε e∈ball (0:ℝ) b:=by
          rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos e.property.1.1.1]
          exact ee
        exact (e.property.2.2 x hx).trans (inside ex).le)
  refine ⟨r,rp,ru,m₀,m₀p,M₀,M₀p,?_⟩
  intro tol tp
  obtain ⟨δ,δp,now⟩:=settled tol tp
  let η':=min (η/2) δ
  have η'p:0<η':=lt_min (half_pos ηp) δp
  have η'l:η'<η:=(min_le_left _ _).trans_lt (half_lt_self ηp)
  refine ⟨η',⟨η'p,η'l⟩,?_⟩
  intro a aa b bb h hh hb J P' n' x hx
  let e:I:=⟨(a,b,h),⟨⟨⟨aa.1,aa.2.trans η'l⟩,bb⟩,hh,hb⟩⟩
  have ea:ε e<δ:=aa.2.trans_le (min_le_right _ _)
  obtain ⟨hz,Px,Nb,angle⟩:=now e ea x hx
  have lap:= (exactL e x hz).symm ▸ Nb
  exact ⟨hz,Px,lap,angle⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_original_fixed_alpha_room_with_a_vanishing_height_modulus_pays_the_physical_comparison_price_of_every_admitted_maximal_roof
