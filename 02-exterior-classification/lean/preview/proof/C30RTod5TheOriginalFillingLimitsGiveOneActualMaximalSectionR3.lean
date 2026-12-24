import C30RSeatHorizontalGraphNormal
import C30RSeatHorizontalLorentz
import C30RSeatHorizontalFirstJets
import TOD4_TOD5_GRAPH_ACTUAL_ONE_DIAGONAL_LIMIT_GLUES_ITS_TRUE_STATIONARY_HEIGHT_AND_EVERY_WRITTEN_LOCAL_PHYSICAL_GERM_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod5_the_native_sharp_matrix_at_one_is_exactly_the_original_source_matrix
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) : c30rGSharpFromOriginal D Q p 1=c30rSourceMetric D p := by
  have lam : c30rSourceLambda 1=0 := by norm_num [c30rSourceLambda]
  have dens (y : M) : actualPhysicalD H Q.a Q.b Q.ψ 1 y=1 := by
    simp [actualPhysicalD,actualPhysicalChi,denominator]
  funext z
  have ratio : c30rSourceL D Q p 1 z=1 := by
    unfold c30rSourceL
    rw [lam]
    simp [dens]
  unfold c30rGSharpFromOriginal horizontalSharpMetric horizontalSharpBase
  rw [ratio,lam,dens]
  simp [sharpC,sharpQ]

/-- Original C30R §7: one sequence of filled physical heights produces
one smooth maximal section of the unchanged Einstein–Maxwell spacetime.
The local compactness price is the actual positive and maximal R11
limit on each open native block, for every receding subsequence.
The global diagonal, genuine original sectional map, and positive
measured Killing lapse in its own true native frame are derived.
This direction never uses f<1, a transformed lapse, or a second
selection of an unrelated physical section. -/
theorem c30rTod5_on_the_same_native_clock_original_filled_graph_compactness_gives_one_uncut_physical_maximal_section
    (D : RestActualOriginalPhysicalEndReceipt H τ) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
    ∀ (O : ℕ→Set (C30RBase H)) (u : ℕ→C30RBase H→ℝ),
    (∀ k,IsOpen (O k))→(∀ p,∃ k,p∈O k)→
    (∀ (k : ℕ) (r : ℕ→ℕ),StrictMono r→
      ∃ (b : ℕ→ℕ) (w : C30RBase H→ℝ),StrictMono b ∧
      ContMDiffOn CutModel RModel ∞ w (O k) ∧
      ∀ p∈O k,
        let v := c30rNativeHeight H w p
        let y := c30rModelCenter H p
        c30rTrueSharpGraphEquation (c30rSourceMetric D p) v y ∧
        0<stationaryGraphPressure (c30rSourceMetric D p) (c30rHeightSlope v) (c30rHeightPoint v y) ∧
        Tendsto (fun n=>u (r (b n)) p) atTop (𝓝 (w p)))→
    ∃ (d : ℕ→ℕ) (w : C30RBase H→ℝ) (σ : C30RBase H→H.actualOutsideOpen),
      StrictMono d ∧ ContMDiff CutModel RModel ∞ w ∧ ContMDiff CutModel STModel ∞ σ ∧
      ∀ p,σ p=D.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
        Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) ∧
        let h := c30rNativeHeight H w p
        let y := c30rModelCenter H p
        let G := c30rSourceMetric D p
        let z := c30rHeightPoint h y
        let m := c30rSourceRoom D p z
        let N := (Real.sqrt (stationaryGraphPressure G (c30rHeightSlope h) z))⁻¹
        let n := mfderiv STModel STModel (c30rSourceRoom D p) z (stationaryGraphNormalCoord G (c30rHeightSlope h) z)
        m=(σ p).val ∧ c30rTrueSharpGraphEquation G h y ∧
        0<stationaryGraphPressure G (c30rHeightSlope h) z ∧
        H.g m n n= -1 ∧
        (∀ a : SpaceModel,H.g m n (mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p h) y a)=0) ∧
        -H.g m n (H.T m)=N ∧ 0<N := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro O u openO cover compact
  let X (k : ℕ) := O k→ℝ
  let read (k n : ℕ) : X k := fun p=>u n p.val
  have prices (k : ℕ) (r : ℕ→ℕ) (rr : StrictMono r) :
      ∃ (b : ℕ→ℕ) (z : X k),StrictMono b ∧ Tendsto (fun n=>read k (r (b n))) atTop (𝓝 z) := by
    obtain ⟨b,v,bm,_,h⟩ := compact k r rr
    exact ⟨b,fun x=>v x.val,bm,tendsto_pi_nhds.mpr (fun p=>(h p.val p.property).2.2)⟩
  obtain ⟨d,a,dm,lim⟩ := actualGraph_one_diagonal_for_all_exhaustion_readouts X read prices
  let L (p : C30RBase H) (v : SpaceModel→ℝ) : Prop :=
    let y := c30rModelCenter H p
    let G := c30rSourceMetric D p
    c30rTrueSharpGraphEquation G v y ∧
      0<stationaryGraphPressure G (c30rHeightSlope v) (c30rHeightPoint v y)
  have unchanged (p : C30RBase H) (v h : SpaceModel→ℝ)
      (e : v=ᶠ[𝓝 ((extChartAt CutModel p) p)]h) : L p h→L p v := by
    intro z
    change c30rTrueSharpGraphEquation (c30rSourceMetric D p) v (c30rModelCenter H p) ∧ _ 
    refine ⟨(c30rTrueSharpGraphEquation_congr (c30rSourceMetric D p) v h
      (c30rModelCenter H p) e).mpr z.1,?_⟩
    rw [c30rTrueGraphPressure_germ (c30rSourceMetric D p) v h (c30rModelCenter H p) e]
    exact z.2
  have patch (k : ℕ) : ∃ v : C30RBase H→ℝ,ContMDiffOn CutModel RModel ∞ v (O k) ∧
      ∀ p∈O k,L p (c30rNativeHeight H v p) ∧ Tendsto (fun n=>u (d n) p) atTop (𝓝 (v p)) := by
    obtain ⟨b,v,bm,vs,h⟩ := compact k d dm
    refine ⟨v,vs,?_⟩
    intro p P
    have all : Tendsto (fun n=>u (d n) p) atTop (𝓝 (a k ⟨p,P⟩)) :=
      tendsto_pi_nhds.mp (lim k) ⟨p,P⟩
    have one := h p P
    have same : v p=a k ⟨p,P⟩ := tendsto_nhds_unique one.2.2 (all.comp bm.tendsto_atTop)
    exact ⟨⟨one.1,one.2.1⟩,same.symm ▸ all⟩
  choose v vs law using patch
  obtain ⟨w,Ws,limit,_,loc⟩ :=
    actualGraph_the_same_diagonal_limit_is_one_global_smooth_stationary_height_with_all_its_original_written_local_germs
      O openO cover u d v vs (fun k p P=>(law k p P).2) L unchanged (fun k p P=>(law k p P).1)
  let σ : C30RBase H→H.actualOutsideOpen := fun p=>D.product (w p,p)
  have ss : ContMDiff CutModel STModel ∞ σ := D.productSmooth.comp (Ws.prodMk contMDiff_id)
  obtain ⟨Q⟩ := actual_normalized_Ernst_potentials_from_original_input H
  refine ⟨d,w,σ,dm,Ws,ss,?_⟩
  intro p
  let h := c30rNativeHeight H w p
  let y := c30rModelCenter H p
  let z := c30rHeightPoint h y
  have zs : c30rInsideSource H p z := by
    change (actualAxisRepack z).2∈(extChartAt CutModel p).target
    rw [show (actualAxisRepack z).2=y from c30rHeightPoint_spatial h y]
    exact (extChartAt CutModel p).map_source (mem_extChartAt_source p)
  have hh : DifferentiableAt ℝ h y := by
    let e := extChartAt CutModel p
    have Y : y∈e.target := e.map_source (mem_extChartAt_source p)
    have r : e.symm y=p := e.left_inv (mem_extChartAt_source p)
    have i : ContMDiffAt CutModel CutModel ∞ e.symm y :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds Y)
    have t : ContMDiffAt CutModel RModel ∞ (w∘e.symm) y := by
      apply ContMDiffAt.comp y _ i
      rw [r]
      exact Ws.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp t).differentiableAt (by simp)
  have qp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p 1) (c30rHeightSlope h) z := by
    rw [c30rTod5_the_native_sharp_matrix_at_one_is_exactly_the_original_source_matrix]
    exact (loc p).2
  have n := c30rTrueStationaryGraphUnitNormal D Q p 1 h y hh zs qp
  rw [c30rSharpIdentityAtOriginalParameter,
      c30rTod5_the_native_sharp_matrix_at_one_is_exactly_the_original_source_matrix] at n
  have actual : c30rSourceRoom D p z=(σ p).val := c30rSourceRoom_reads_graph_event D p w
  exact ⟨rfl,D.orbit _ _,limit p,actual,(loc p).1,(loc p).2,n.1,n.2.1,n.2.2,
    inv_pos.mpr (Real.sqrt_pos.mpr (loc p).2)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_on_the_same_native_clock_original_filled_graph_compactness_gives_one_uncut_physical_maximal_section
