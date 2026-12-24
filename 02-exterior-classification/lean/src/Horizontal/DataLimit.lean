import C30RSeatHorizontalWrittenDivergence

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section

theorem c30rWrittenDataLimit (v : ℕ→C30RGraphDatum) (w : C30RGraphDatum) (J : ℕ→Ix4→C30RGraphDatum) (K:Ix4→C30RGraphDatum)
    (pv : 0<c30rPRead w.1⁻¹ w.2) (u : IsUnit w.1.det) (V:Tendsto v atTop (𝓝 w))
    (d : ∀ a,Tendsto (fun n=>J n a) atTop (𝓝 (K a))) :
    Tendsto (fun n=>c30rGraphDivergenceData (v n) (J n)) atTop (𝓝 (c30rGraphDivergenceData w K)) := by
  have iv (a b : Ix4) : Tendsto (fun n=>(v n).1⁻¹ a b) atTop (𝓝 (w.1⁻¹ a b)) := by
    have ir : (Ring.inverse : ℝ→ℝ)=Inv.inv := funext (fun t=>Ring.inverse_eq_inv t)
    have i : Tendsto (fun n=>(v n).1⁻¹) atTop (𝓝 w.1⁻¹) :=
      (continuousAt_matrix_inv w.1 (by rw [ir];exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp u))).tendsto.comp (continuous_fst.continuousAt.tendsto.comp V)
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp i a) b
  have KJ (k i j:Ix4) : Tendsto (fun n=>(J n k).1 i j) atTop (𝓝 ((K k).1 i j)) :=
    (c30rEntryMap i j).continuous.continuousAt.tendsto.comp (d k)
  have nL (i:Ix4) := c30rNormalDataSmooth i w u pv
  have wp (a i j:Ix4) : Tendsto (fun n=>c30rWrittenConnection (v n) (J n) a i j) atTop (𝓝 (c30rWrittenConnection w K a i j)) := by
    unfold c30rWrittenConnection
    exact (tendsto_finsetSum _ (fun b _=>(iv a b).mul (((KJ i b j).add (KJ j b i)).sub (KJ b i j)))).div_const _
  have e : Continuous (fun t : (C30RGraphDatum→L[ℝ]ℝ)×C30RGraphDatum=>t.1 t.2) := continuous_fst.clm_apply continuous_snd
  have a (i : Ix4) : Tendsto (fun n=>fderiv ℝ (c30rNormalFromDatum i) (v n) (J n i)) atTop
      (𝓝 (fderiv ℝ (c30rNormalFromDatum i) w (K i))) :=
    e.continuousAt.tendsto.comp ((((nL i).continuousAt_fderiv (by simp)).tendsto.comp V).prodMk_nhds (d i))
  unfold c30rGraphDivergenceData
  exact tendsto_finsetSum _ (fun i _=>(a i).add (tendsto_finsetSum _ (fun j _=>(wp i i j).mul ((nL j).continuousAt.tendsto.comp V))))

theorem c30rActualGraphDivergenceLimitViaData
    (G : ℕ→Cov2) (K : Cov2) (p : ℕ→GraphSlopeField) (q : GraphSlopeField)
    (z : ℕ→SpaceTimeModel) (y : SpaceTimeModel)
    (pre : ∀ᶠ n in atTop,0<stationaryGraphPressure (G n) (p n) (z n) ∧ DifferentiableAt ℝ (c30rMetricSlope (G n) (p n)) (z n))
    (pos : 0<stationaryGraphPressure K q y) (dif : DifferentiableAt ℝ (c30rMetricSlope K q) y)
    (val : Tendsto (fun n=>c30rMetricSlope (G n) (p n) (z n)) atTop (𝓝 (c30rMetricSlope K q y)))
    (jet : ∀ a,Tendsto (fun n=>fderiv ℝ (c30rMetricSlope (G n) (p n)) (z n) (eAxis a)) atTop
      (𝓝 (fderiv ℝ (c30rMetricSlope K q) y (eAxis a)))) :
    Tendsto (fun n=>chartVectorDivergence (G n) (stationaryGraphNormalCoord (G n) (p n)) (z n)) atTop
      (𝓝 (chartVectorDivergence K (stationaryGraphNormalCoord K q) y)) := by
  let a:=fun n=>c30rMetricSlope (G n) (p n) (z n)
  let b:=c30rMetricSlope K q y
  let A:=fun n i=>fderiv ℝ (c30rMetricSlope (G n) (p n)) (z n) (eAxis i)
  let B:=fun i=>fderiv ℝ (c30rMetricSlope K q) y (eAxis i)
  have L:=c30rWrittenDataLimit a b A B pos (c30rPositiveGraphHasMetricUnit K q y pos) val jet
  rw [c30rWrittenDivergenceIsTrue K q y pos dif]
  exact L.congr' (pre.mono (fun n h=>(c30rWrittenDivergenceIsTrue (G n) (p n) (z n) h.1 h.2).symm))

theorem c30rOriginalSharpEquationSurvivesTrueJetsViaData
    (G : ℕ→Cov2) (K : Cov2) (u : ℕ→SpaceModel→ℝ) (v : SpaceModel→ℝ) (x : SpaceModel)
    (positive : ∀ᶠ n in atTop,0<stationaryGraphPressure (G n) (c30rHeightSlope (u n)) (c30rHeightPoint (u n) x) ∧
      DifferentiableAt ℝ (c30rMetricSlope (G n) (c30rHeightSlope (u n))) (c30rHeightPoint (u n) x))
    (pos : 0<stationaryGraphPressure K (c30rHeightSlope v) (c30rHeightPoint v x))
    (dif : DifferentiableAt ℝ (c30rMetricSlope K (c30rHeightSlope v)) (c30rHeightPoint v x))
    (val : Tendsto (fun n=>c30rMetricSlope (G n) (c30rHeightSlope (u n)) (c30rHeightPoint (u n) x)) atTop
      (𝓝 (c30rMetricSlope K (c30rHeightSlope v) (c30rHeightPoint v x))))
    (jet : ∀ a,Tendsto (fun n=>fderiv ℝ (c30rMetricSlope (G n) (c30rHeightSlope (u n))) (c30rHeightPoint (u n) x) (eAxis a)) atTop
      (𝓝 (fderiv ℝ (c30rMetricSlope K (c30rHeightSlope v)) (c30rHeightPoint v x) (eAxis a))))
    (eq : ∀ᶠ n in atTop,c30rTrueSharpGraphEquation (G n) (u n) x) : c30rTrueSharpGraphEquation K v x :=
  tendsto_nhds_unique (c30rActualGraphDivergenceLimitViaData G K (fun n=>c30rHeightSlope (u n)) (c30rHeightSlope v) _ _ positive pos dif val jet)
    (tendsto_const_nhds.congr' (eq.mono (fun _ h=>h.symm)))


#print axioms c30rOriginalSharpEquationSurvivesTrueJetsViaData
end
end EMClassification.Tod4
