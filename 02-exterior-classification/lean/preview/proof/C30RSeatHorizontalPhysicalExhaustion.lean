import C30RSeatHorizontalGraphGerms
import C30RSeatHorizontalContactPressure
import TOD4_TOD5_GRAPH_ACTUAL_ONE_DIAGONAL_LIMIT_GLUES_ITS_TRUE_STATIONARY_HEIGHT_AND_EVERY_WRITTEN_LOCAL_PHYSICAL_GERM_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

abbrev C30RBase (H : ClassificationInput (M:=M) (S:=S)) := OrbitSpace H.flow H.outside

def c30rModelCenter (H : ClassificationInput (M:=M) (S:=S)) (p : C30RBase H) : SpaceModel :=
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  extChartAt CutModel p p

def c30rNativeHeight (H : ClassificationInput (M:=M) (S:=S)) (w : C30RBase H→ℝ) (p : C30RBase H) : SpaceModel→ℝ :=
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  w∘(extChartAt CutModel p).symm

def c30rPhysicalReadout (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (s : ℝ) (u : C30RBase H→ℝ) (p : C30RBase H) : ℝ×ℝ×ℝ :=
  let w := c30rNativeHeight H u p
  let y := c30rHeightPoint w (c30rModelCenter H p)
  (u p,c30rSourceL D Q p s y,stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) y)

theorem c30rPhysicalSharp_symmetric (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (z : SpaceTimeModel) :
    (c30rGSharpFromOriginal D Q p s z).transpose=c30rGSharpFromOriginal D Q p s z := by
  let g := c30rSourceMetric D p z
  have sy (i j : Ix4) : g i j=g j i := actualMetric_symmetry H.g H.lorentz (c30rSourceRoom D p z) _ _
  ext i j
  simp only [c30rGSharpFromOriginal,horizontalSharpMetric,horizontalSharpBase,Matrix.transpose_apply,Matrix.smul_apply,
    Matrix.sub_apply,rankTerm_slot,smul_eq_mul]
  rw [show c30rSourceMetric D p z j i=c30rSourceMetric D p z i j from sy j i]
  ring

theorem c30rPressure_forces_metric_nonsingular (G : Cov2) (p : GraphSlopeField) (z : SpaceTimeModel)
    (pos : 0<stationaryGraphPressure G p z) : IsUnit (G z).det := by
  by_contra no
  have zero := Matrix.nonsing_inv_apply_not_isUnit (G z) no
  simp [stationaryGraphPressure,zero] at pos

/-- Four-dimensional divergence of the actual raised graph normal,
positive graph pressure, and the physical contact upper bound.
All four fields are evaluated in the same original spacetime event.
There is no arbitrary lapse or equation operator in this target. -/
def c30rZeroPhysicalGraphLaw (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (w : SpaceModel→ℝ) : Prop :=
  let x := c30rModelCenter H p
  let z := c30rHeightPoint w x
  let G := c30rGSharpFromOriginal D Q p 0
  let L := c30rSourceL D Q p 0 z
  let P := stationaryGraphPressure G (c30rHeightSlope w) z
  let N := L^(-(2/3):ℝ)*(-chartB G z (stationaryGraphNormalCoord G (c30rHeightSlope w) z) (eAxis 0))
  c30rTrueSharpGraphEquation G w x ∧ 0<L ∧ 4*(L^(1/3:ℝ))^2≤P ∧ 0<P ∧ 0<N ∧ N≤c30rLocalMassRead 0 L

theorem c30rZeroPhysicalGraphLaw_germ (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (v w : SpaceModel→ℝ) (eq : v=ᶠ[𝓝 (c30rModelCenter H p)]w) :
    c30rZeroPhysicalGraphLaw D Q p w→c30rZeroPhysicalGraphLaw D Q p v := by
  let x := c30rModelCenter H p
  let G := c30rGSharpFromOriginal D Q p 0
  obtain ⟨jp,sp⟩ := c30rHeightSlope_germ v w x eq
  have nz := (c30rGraphNormal_germ G _ _ _ sp).eq_of_nhds
  have pr := c30rTrueGraphPressure_germ G v w x eq
  have ge := c30rTrueSharpGraphEquation_congr G v w x eq
  change (c30rTrueSharpGraphEquation G w x ∧ _) → c30rTrueSharpGraphEquation G v x ∧ _
  rintro ⟨g,h⟩
  refine ⟨ge.mpr g,?_⟩
  change 0<c30rSourceL D Q p 0 (c30rHeightPoint v x) ∧ _ at ⊢
  rw [pr,nz,jp]
  exact h

/-- This discharges the global limiting step with data genuinely read
on the original product. What still needs a construction is the
sequence of positive filling graphs, its local subsequential
compactness in physical graph heights and their two continuous
observables, and the local limiting sharp equation. The positive
limiting pressure, the lower/upper lapse, the simultaneous glue and
the smooth physical section are outputs, not premises. -/
theorem c30rPhysicalExhaustionGivesActualSection
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
    ∀ (O : ℕ→Set (C30RBase H)) (u : ℕ→C30RBase H→ℝ) (s : ℕ→ℝ),
    (∀ k,IsOpen (O k)) → (∀ p,∃ k,p∈O k) → Tendsto s atTop (𝓝 0) →
    (∀ p,∀ᶠ i in atTop,
      let data := c30rPhysicalReadout D Q (s i) (u i) p
      0≤s i ∧ s i≤1 ∧ 0<data.2.1 ∧ 0<data.2.2 ∧ c30rScaledPhysicalLapse (s i) data.2.1 data.2.2≤c30rLocalMassRead (s i) data.2.1) →
    (∀ (k : ℕ) (r : ℕ→ℕ),StrictMono r→∃ (b : ℕ→ℕ) (w : C30RBase H→ℝ),StrictMono b ∧
      ContMDiffOn CutModel 𝓘(ℝ,ℝ) ∞ w (O k) ∧ ∀ p∈O k,
        let v := c30rNativeHeight H w p
        let data := c30rPhysicalReadout D Q 0 w p
        c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p 0) v (c30rModelCenter H p) ∧ 0<data.2.1 ∧
        Tendsto (fun n=>c30rPhysicalReadout D Q (s (r (b n))) (u (r (b n))) p) atTop (𝓝 data)) →
    ∃ (d : ℕ→ℕ) (w : C30RBase H→ℝ) (sectionMap : C30RBase H→H.actualOutsideOpen),StrictMono d ∧
      ContMDiff CutModel 𝓘(ℝ,ℝ) ∞ w ∧ ContMDiff CutModel STModel ∞ sectionMap ∧
      ∀ p,sectionMap p=D.product (w p,p) ∧ H.actualOrbitProjection (sectionMap p)=p ∧
        c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) ∧
        Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro O u s op cover sL upper compact
  let X k := (O k)→ℝ
  let v (k n : ℕ) : X k := fun p=>u n p.val
  have ec (k : ℕ) (r : ℕ→ℕ) (rr : StrictMono r) :
      ∃ (b : ℕ→ℕ) (a : X k),StrictMono b ∧ Tendsto (fun n=>v k (r (b n))) atTop (𝓝 a) := by
    obtain ⟨b,w,bb,_,loc⟩ := compact k r rr
    refine ⟨b,fun p=>w p.val,bb,tendsto_pi_nhds.mpr (fun p=>continuous_fst.continuousAt.tendsto.comp (loc p.val p.property).2.2)⟩
  obtain ⟨d,a,dd,lim⟩ := actualGraph_one_diagonal_for_all_exhaustion_readouts X v ec
  have patch (k : ℕ) : ∃ w : C30RBase H→ℝ,ContMDiffOn CutModel 𝓘(ℝ,ℝ) ∞ w (O k) ∧
      ∀ p∈O k,c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) ∧ Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) := by
    obtain ⟨b,w,bb,ws,localL⟩ := compact k d dd
    refine ⟨w,ws,?_⟩
    intro p hp
    obtain ⟨eq,lp,localP⟩ := localL p hp
    let y := c30rNativeHeight H w p
    let z := c30rHeightPoint y (c30rModelCenter H p)
    let G := c30rGSharpFromOriginal D Q p 0
    let L := c30rSourceL D Q p 0 z
    let P := stationaryGraphPressure G (c30rHeightSlope y) z
    let A := c30rPhysicalReadout D Q 0 w p
    let j := d ∘ b
    have jd : Tendsto j atTop atTop := dd.tendsto_atTop.comp bb.tendsto_atTop
    have lL : Tendsto (fun n=>(c30rPhysicalReadout D Q (s (j n)) (u (j n)) p).2.1) atTop (𝓝 L) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp localP
    have pL : Tendsto (fun n=>(c30rPhysicalReadout D Q (s (j n)) (u (j n)) p).2.2) atTop (𝓝 P) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp localP
    obtain ⟨room,pp,npos,nup,_⟩ := c30rClosedContactPaysLimitingCone (s ∘ j)
      (fun n=>(c30rPhysicalReadout D Q (s (j n)) (u (j n)) p).2.1)
      (fun n=>(c30rPhysicalReadout D Q (s (j n)) (u (j n)) p).2.2) L P
      (sL.comp jd) lL pL lp (jd.eventually (upper p))
    have measure : c30rScaledPhysicalLapse 0 L P=L^(-(2/3):ℝ)*(-chartB G z (stationaryGraphNormalCoord G (c30rHeightSlope y) z) (eAxis 0)) := by
      simpa using c30rScaledPhysicalLapse_is_pairing G (c30rHeightSlope y) z (c30rPhysicalSharp_symmetric D Q p 0 z)
        (c30rPressure_forces_metric_nonsingular G _ z pp) 0 L lp
    rw [measure] at npos nup
    have hp' : Tendsto (fun n=>u (d n) p) atTop (𝓝 (a k ⟨p,hp⟩)) := tendsto_pi_nhds.mp (lim k) ⟨p,hp⟩
    have height : Tendsto (fun n=>u (j n) p) atTop (𝓝 (w p)) := continuous_fst.continuousAt.tendsto.comp localP
    have same : w p=a k ⟨p,hp⟩ := tendsto_nhds_unique height (hp'.comp bb.tendsto_atTop)
    exact ⟨⟨eq,lp,room,pp,npos,nup⟩,same.symm ▸ hp'⟩
  choose w ws props using patch
  obtain ⟨W,sw,hlim,_,law⟩ := actualGraph_the_same_diagonal_limit_is_one_global_smooth_stationary_height_with_all_its_original_written_local_germs
    O op cover u d w ws (fun k p hp=>(props k p hp).2) (c30rZeroPhysicalGraphLaw D Q)
    (fun p v w e=>c30rZeroPhysicalGraphLaw_germ D Q p v w e) (fun k p hp=>(props k p hp).1)
  let sec : C30RBase H→H.actualOutsideOpen := fun p=>D.product (W p,p)
  have sc : ContMDiff CutModel STModel ∞ sec := D.productSmooth.comp (sw.prodMk contMDiff_id)
  exact ⟨d,W,sec,dd,sw,sc,fun p=>⟨rfl,D.orbit _ _,law p,hlim p⟩⟩

#print axioms c30rPhysicalExhaustionGivesActualSection
end
end EMClassification.Tod4
