import C30RSeatSpin.OriginalPhysicalTheSameJoinedBandItsOwnTemporalTimeAndTrueRimAnglesSupplyTheExactNativeContinuationRooms
import C30RSeatSpin.OriginalPhysicalTheFixedLateGraphClockKeepsItsFutureSignAcrossTheSameActualContinuousFilledColumnsR3
import C30RTod5TheSameTemporalComparisonPressureOpensOneWholePhysicalBufferAtAllNearbyClosedParametersR2

/-! The reference is an actual late member of the same family of
maximal graphs. Its positive centered pressure and a true rim angle
pay the compact native observations, including at a relative endpoint.
Neither a second temporal height nor an extended Ernst family is used. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

theorem c30rTod2_the_one_actual_late_core_reference_and_its_measured_rim_pay_all_the_native_continuation_observations
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ) (δ₀ : 0<δ) (δ₁ : δ<1)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (C : ∀ r∈Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F r)
    (Ccont : ∀ p y,y∈(A.chart p).target→Continuous (fun r : Icc δ (1:ℝ)=>(C r.val r.property).v p y))
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
        actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b))
    (initial : ∀ r (R : r∈Icc δ (1:ℝ)),∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp r).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),(C r R).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ)) (ts : Tendsto t atTop (𝓝 s))
    (x₀ : B) (u : ℕ→B→ᵇℝ)
    (U : ∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n))
    (K : Set B) (Kc : IsCompact K) (j : ℕ)
    (ε : ℝ) (jc : |(t j).val-s.val|<ε)
    (center : ∀ r∈Icc δ (1:ℝ),|r-s.val|<ε→∀ x∈K,
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((u j)∘(A.chart x).symm))
    (H : ℝ) (H₀ : 0≤H) (height : ∀ n x,x∈K→u n x∈Icc (-H) H)
    (rim : ℝ) (rim₁ : 1≤rim) (n₀ : ℕ)
    (boundary : ∀ n≥n₀,∀ x∈K\interior K,
      let uc := fun p=>(contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))).of_le
        (show (2:ℕ∞ω)≤∞ by simp)
      let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) uc (U n).2.2.1
      R.writtenFixedComparisonAngle (u j) x (A.chart x x)≤rim) :
    (∃ N M,1≤M ∧ ∀ n≥N,∀ x∈K,
      let uc := fun p=>(contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))).of_le
        (show (2:ℕ∞ω)≤∞ by simp)
      let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) uc (U n).2.2.1
      R.writtenFixedComparisonAngle (u j) x (A.chart x x)∈Icc 1 M) ∧
    ∀ p y,y∈(A.chart p).target→(A.chart p).symm y∈interior K→
      Nonempty (C30RTod5ObservedPhysicalComparisonChart A F s.val (fun n=>(t n).val) u p y) := by
  let w : B→ℝ := u j
  let c : ℝ := 1+(H-(-H))
  have UC (n : ℕ) (p : B) : ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target :=
    contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))
  have UC₂ (n : ℕ) (p : B) : ContDiffOn ℝ 2 (u n∘(A.chart p).symm) (A.chart p).target :=
    (UC n p).of_le (by simp)
  let PP (n : ℕ) : (F.nativeSharp (t n).val).pressureAdmissible 0 (u n) := (U n).2.2.1
  let e := (|(t j).val-s.val|+ε)/2
  let d := (|(t j).val-s.val|+e)/2
  have je : |(t j).val-s.val|<e := by dsimp only [e]; linarith only [jc]
  have jd : |(t j).val-s.val|<d := by dsimp only [d]; linarith only [je]
  have de : d<e := by dsimp only [d]; linarith only [je]
  have ee : e<ε := by dsimp only [e]; linarith only [jc]
  have dp : 0<d := (abs_nonneg _).trans_lt jd
  obtain ⟨V,Vo,KV,posV⟩ :=
    c30rTod5_positive_pressure_on_the_same_retained_core_opens_one_common_true_spatial_buffer
      A F δ joint w (UC₂ j) s K ε e ee center
  let J := Icc δ (1:ℝ)∩Icc (s.val-d) (s.val+d)
  have Jc : IsPreconnected J := ((convex_Icc δ (1:ℝ)).inter (convex_Icc (s.val-d) (s.val+d))).isPreconnected
  have near (r : ℝ) (R : r∈J) : |r-s.val|<e := by
    have b : |r-s.val|≤d := abs_le.mpr ⟨by linarith only [R.2.1],by linarith only [R.2.2]⟩
    exact b.trans_lt de
  have inJ (r : ℝ) (R : r∈Icc δ (1:ℝ)) (rD : |r-s.val|<d) : r∈J := by
    obtain ⟨l,h⟩ := abs_lt.mp rD
    exact ⟨R,by linarith only [l],by linarith only [h]⟩
  have jJ : (t j).val∈J := inJ (t j).val (t j).property jd
  let CJ (r : ℝ) (R : r∈J) : C30RTod5PhysicalFutureAffineColumn A F r := C r R.1
  have square (r : ℝ) (R : r∈J) (p : B) (z : SpaceTimeModel)
      (Y : (actualAxisRepack z).2∈(A.chart p).target)
      (X : (A.chart p).symm (actualAxisRepack z).2∈V) :
      0<graphActualClockSquare ((F.nativeSharp r).metricAt 0 p)
        (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c) z := by
    let y := (actualAxisRepack z).2
    let a := (actualAxisRepack z).1
    have G := c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
      A (F.nativeSharp r) 0 w (UC₂ j) p y Y c a
    have zRead : actualAxisRepack.symm (a,y)=z := actualAxisRepack.symm_apply_apply z
    have price : 0<graphActualClockSquare ((F.nativeSharp r).metricAt 0 p)
        (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c) (actualAxisRepack.symm (a,y)) := by
      rw [G]
      exact posV r R.1 (near r R) _ X
    exact zRead ▸ price
  have orient (r : ℝ) (R : r∈J) (p : B) (y : SpaceModel)
      (Y : y∈(A.chart p).target) (X : (A.chart p).symm y∈V) (a : ℝ) :
      0<fderiv ℝ (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c)
        (actualAxisRepack.symm (a,y)) (actualAxisRepack.symm (1,(CJ r R).v p y)) := by
    classical
    let v (r : ℝ) : SpaceModel := if R : r∈Icc δ (1:ℝ) then (C r R).v p y else 0
    have vr (r : ℝ) (R : r∈J) : (CJ r R).v p y=v r := by simp only [CJ,v,dif_pos R.1]
    have cv : ContinuousOn v J := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let m (a : J) : Icc δ (1:ℝ) := ⟨a.val,a.property.1⟩
      have mc : Continuous m := continuous_subtype_val.subtype_mk _
      have E : (J.domRestrict v)=(fun r : Icc δ (1:ℝ)=>(C r.val r.property).v p y)∘m := by
        funext x
        exact (vr x.val x.property).symm
      rw [E]
      exact (Ccont p y Y).comp mc
    refine c30rTod2_the_same_late_reference_graph_clock_keeps_its_actual_future_sign_for_the_same_continuous_filled_columns
      A F J Jc CJ p y Y v cv vr (t j).val jJ w (UC₂ j) (PP j)
      (fun r R=>Lor r R.1) (initial (t j).val (t j).property) c ?_ r R a
    intro b B
    let z := actualAxisRepack.symm ((0:ℝ),y)
    have y0 : (actualAxisRepack z).2=y := by simp only [z,ContinuousLinearEquiv.apply_symm_apply]
    exact square b B p z (y0.symm ▸ Y) (y0.symm ▸ X)
  obtain ⟨N,M,M₁,angles⟩ :=
    c30rTod2_the_closed_positive_sharp_band_pays_the_actual_fixed_weighted_angle_on_the_same_filled_graphs_even_at_its_endpoint
      A F δ δ₀ δ₁ joint C Lor initial s t ts u UC PP (fun n=>(U n).2.2.2)
      K Kc V Vo KV w (u j).continuous (UC j) (-H) H rim ((neg_nonpos.mpr H₀).trans H₀) rim₁
      (height j) d dp
      (fun r R D p z Y x=>square r (inJ r R D) p z Y x)
      (fun r R D p y Y x=>orient r (inJ r R D) p y Y x (-H))
      n₀ (fun n _=>height n) boundary
  refine ⟨⟨N,M,M₁,angles⟩,?_⟩
  intro p y Y X
  have bound : ∀ n≥N,∀ x∈interior K,
      let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) (UC₂ n) (PP n)
      R.writtenFixedComparisonAngle w x (A.chart x x)∈Icc 1 M :=
    fun n hn x hx=>angles n hn x (interior_subset hx)
  let v := (C s.val s.property).v p y
  let z := actualAxisRepack.symm ((0:ℝ),y)
  have y0 : (actualAxisRepack z).2=y := by simp only [z,ContinuousLinearEquiv.apply_symm_apply]
  have sJ : s.val∈J := inJ s.val s.property (by simpa only [sub_self,abs_zero] using dp)
  have square₀ := square s.val sJ p z (y0.symm ▸ Y) (y0.symm ▸ KV (interior_subset X))
  have tilt : chartB ((F.nativeSharp s.val).metricAt 0 p) z
      (actualAxisRepack.symm ((1:ℝ),v)) (actualAxisRepack.symm ((1:ℝ),v))<0 :=
    (C s.val s.property).actualTimelike p y Y
  exact c30rTod5_the_fixed_angle_of_one_actual_buffered_region_gives_its_own_native_compact_observation
    A F s.val (fun n=>(t n).val) u w UC₂ (UC j) PP (interior K) isOpen_interior N M
    (zero_le_one.trans M₁) bound p y Y X c v
    ⟨square₀,tilt,orient s.val sJ p y Y (KV (interior_subset X)) 0⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_one_actual_late_core_reference_and_its_measured_rim_pay_all_the_native_continuation_observations

