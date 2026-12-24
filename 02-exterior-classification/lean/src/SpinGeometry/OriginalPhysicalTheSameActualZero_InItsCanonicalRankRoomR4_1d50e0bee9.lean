import C30RSeatHorizontalCanonicalFrame
import C30RSeatHorizontalNativeSmoothRank
import C30RSeatHorizontalPhysicalExhaustion
import C30RSeatSpin.OriginalPhysicalTheSameStationaryMaximalFluxIsExactlyTheDivergenceOfItsOwnWrittenUnitNormal

/-! Convert the genuine sharp zero-height equation into the ordinary
immersion maximal gauge in the canonical rank chart of that very
height. The ambient normal is the actual normalized raised graph
conormal, not a second supplied normal or a second equation. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix Metric Tod3.RestHarmonic Tod3.ChartCovariance
  Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rTod5_the_true_zero_height_graph_already_has_its_own_ordinary_maximal_gauge_in_its_canonical_rank_room
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (u : C30RBase H→ℝ) (q : C30RBase H)
    (subcritical : ∀ x∈H.outside,c30rOriginalF H x<1) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let w := c30rNativeHeight H u q
    let b := c30rModelCenter H q
    let j := c30rHeightPoint w
    let z := j b
    let v := c30rCanonicalHeightGauge D Q q 0 w
    let A := c30rSourceRankField D Q q 0 v
    let n := c30rTrueRankedNormal D Q q 0 v (c30rHeightSlope w)
    ContMDiff CutModel RModel ∞ u →
    c30rZeroPhysicalGraphLaw D Q q w →
    MetricConnectionAt A z ∧ (A z).det<0 ∧ ContDiffAt ℝ ∞ n z ∧
      actualGraphImmersionMaximalGauge A j (n∘j) b=0 ∧
      ∃ U : Set SpaceTimeModel,IsOpen U ∧ z∈U ∧
        (∀ i k : Ix4,ContDiffOn ℝ ∞ (fun x=>A x i k) U) ∧
        (∀x∈U,(A x).det≠0) ∧ (∀x,(A x).transpose=A x) := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro w b j z v A n uS law
  let e := extChartAt CutModel q
  let G := c30rGSharpFromOriginal D Q q 0
  let f := c30rHeightSlope w
  let r := c30rSourceRoom D q
  let P := stationaryGraphPressure G f
  have s : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have f0 (x : SpaceTimeModel) : c30rOriginalF H (r x)<1 :=
    subcritical _ (D.product ((actualAxisRepack x).1,e.symm (actualAxisRepack x).2)).property
  have bI : b∈e.target := e.map_source (mem_extChartAt_source q)
  have zI : c30rInsideSource H q z := by
    change (actualAxisRepack (j b)).2∈e.target
    rw [c30rHeightPoint_spatial]
    exact bI
  have P0 : 0<P z := law.2.2.2.1
  have wSmooth (y : SpaceModel) (hy : y∈e.target) : ContDiffAt ℝ ∞ w y := by
    have ei : ContMDiffAt CutModel CutModel ∞ e.symm y :=
      (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hy)
    exact contMDiffAt_iff_contDiffAt.mp (uS.contMDiffAt.comp y ei)
  have jj (y : SpaceModel) (hy : y∈e.target) : ContDiffAt ℝ ∞ j y :=
    actualAxisRepack.symm.contDiff.contDiffAt.comp y ((wSmooth y hy).prodMk contDiffAt_id)
  have pay (x : SpaceTimeModel) (hi : c30rInsideSource H q x) :
      ContDiffAt ℝ ∞ w (c30rSpatialProjection x) ∧
      ContDiffAt ℝ ∞ G x ∧ ContDiffAt ℝ ∞ f x ∧
      ∀ i,ContDiffAt ℝ ∞ (fun t=>v t i) x := by
    have ws : ContDiffAt ℝ ∞ w (c30rSpatialProjection x) := wSmooth _ hi
    have fs : ContDiffAt ℝ ∞ f x := c30rReadSpatialDerivative.contDiff.contDiffAt.comp x
      ((ws.fderiv_right (m:=∞) (by simp)).comp x c30rSpatialProjection.contDiff.contDiffAt)
    have gS : ContDiffAt ℝ ∞ (c30rSourceMetric D q) x := by
      change ContDiffAt ℝ ∞ (fun t=>(c30rOldData D Q q t).1) x
      exact contDiff_fst.contDiffAt.comp x (c30rGenuineOriginalSourceDataSmooth D Q q x hi)
    obtain ⟨g,d,L⟩ := c30rGenuineSharpMetricAndPricesSmooth D Q q 0 s x hi (f0 x)
    refine ⟨ws,g,fs,?_⟩
    intro i
    refine Fin.cases ?_ (fun k=>?_) i
    · exact contDiffAt_const.sub d
    · exact (((contDiffAt_const.mul L).mul (contDiffAt_pi.mp (contDiffAt_pi.mp gS (0:Ix4)) k.succ)).sub
        ((contDiffAt_const.sub L).mul (contDiffAt_pi.mp fs k)))
  have po : ∀ᶠ x in 𝓝 z,0<P x := by
    obtain ⟨_,gs,fs,_⟩ := pay z zI
    have gJ : MetricJetAt G z := fun i k=>differentiableAt_pi.mp
      (differentiableAt_pi.mp (gs.differentiableAt (by simp)) i) k
    exact (c30rTrueSharpGraphPressureContinuousAt G f z gJ (fs.differentiableAt (by simp)) P0).eventually
      (Ioi_mem_nhds P0)
  have near : ∀ᶠ x in 𝓝 z,c30rInsideSource H q x ∧ 0<P x :=
    ((c30rInsideSourceOpen H q).eventually_mem zI).and po
  obtain ⟨U,Ugood,Uo,zU⟩ := _root_.eventually_nhds_iff.mp near
  have Jdata (x : SpaceTimeModel) (hi : c30rInsideSource H q x) (hp : 0<P x) :
      MetricJetAt A x ∧ (A x).det<0 ∧ (∀t,(A t).transpose=A t) ∧ DifferentiableAt ℝ n x ∧
      ∀ᶠ t in 𝓝 x,chartB A t (n t) (n t)= -1 := by
    obtain ⟨ws,_,_,vs⟩ := pay x hi
    have wd : DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection x) :=
      (ws.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
    exact c30rActualRankFieldAndNormalJets D Q q 0 s w x hi (f0 x) wd hp v
      (Filter.Eventually.of_forall (fun _=>rfl)) (fun i=>(vs i).differentiableAt (by simp))
  have entries (i k : Ix4) : ContDiffOn ℝ ∞ (fun x=>A x i k) U := by
    intro x hx
    obtain ⟨hi,hp⟩ := Ugood x hx
    obtain ⟨ws,_,_,vs⟩ := pay x hi
    have sm := (c30rTrueSmoothRankAndNormal D Q q 0 s w x ws hi (f0 x) hp v vs).1
    exact (contDiffAt_pi.mp (contDiffAt_pi.mp sm i) k).contDiffWithinAt
  obtain ⟨zJ,zdet,zsym,_,un⟩ := Jdata z zI P0
  have conn : MetricConnectionAt A z :=
    actual_genericChartMetricConnectionAt A U Uo entries
      (fun x i k=>congrArg (fun B : Matrix Ix4 Ix4 ℝ=>B k i) (zsym x))
      (fun x hx=>(Jdata x (Ugood x hx).1 (Ugood x hx).2).2.1.ne) z zU
  have nS : ContDiffAt ℝ ∞ n z :=
    (c30rTrueSmoothRankAndNormal D Q q 0 s w z (pay z zI).1 zI (f0 z) P0 v (pay z zI).2.2.2).2
  have ort : ∀ᶠ y in 𝓝 b,∀ k : SpaceModel,chartB A (j y) (n (j y)) (fderiv ℝ j y k)=0 := by
    have jC := jj b bI
    have Y : Tendsto j (𝓝 b) (𝓝 z) := jC.continuousAt
    filter_upwards [(isOpen_extChartAt_target q).eventually_mem bI,Y.eventually po] with y hy dp
    have hi : c30rInsideSource H q (j y) := by
      change (actualAxisRepack (j y)).2∈e.target
      rw [c30rHeightPoint_spatial]
      exact hy
    have o := (c30rTrueCanonicalHeightHasItsOwnOrdinaryShape D Q q 0 s w y
      ((wSmooth y hy).of_le (by norm_num)) hi (f0 (j y)) dp).2.1
    intro k
    have ex : (∑ i : Ix3,k i • endUnitAxis i)=k := by
      ext d
      simp [endUnitAxis,smul_eq_mul,eq_comm]
    calc
      _ = ∑ i : Ix3,k i * (chartB A (j y) (n (j y)) (fderiv ℝ j y (endUnitAxis i))) := by
        nth_rewrite 1 [←ex]
        simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
      _ = 0 := Finset.sum_eq_zero (fun i _=>by rw [o i,mul_zero])
  have wd := (wSmooth b bI).of_le (m:=2) (by norm_num)
  have got := c30rTrueCanonicalHeightHasItsOwnOrdinaryShape D Q q 0 s w b wd zI (f0 z) P0
  have hh : actualGraphImmersionNativeH A j b=c30rTrueInducedHorizontalGram D Q q 0 w b := by
    ext i k
    exact got.2.2.1 i k
  have unitDet : IsUnit (actualGraphImmersionNativeH A j b).det := by
    rw [hh]
    exact isUnit_iff_ne_zero.mpr
      (c30rTruePhysicalHorizontalVolumeOnActualGraph D Q q 0 s w b (wd.differentiableAt (by norm_num)) zI (f0 z) P0).1.ne'
  have zz : chartVectorDivergence A n z=0 := got.2.2.2.1.trans (got.2.2.2.2.mp law.1)
  exact ⟨conn,zdet,nS,(actualGraph_the_true_ambient_unit_extension_normal_divergence_is_the_own_native_immersion_maximal_gauge
    A j n b conn ((jj b bI).of_le (by norm_num)) (nS.differentiableAt (by simp)) un ort unitDet).symm.trans zz,
    U,Uo,zU,entries,(fun x hx=>(Jdata x (Ugood x hx).1 (Ugood x hx).2).2.1.ne),zsym⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_zero_height_graph_already_has_its_own_ordinary_maximal_gauge_in_its_canonical_rank_room
