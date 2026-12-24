import C30RTod5CofinalNativeRoomsReadTheExactOriginalHeightsAndTensorsR4
import C30RTod5TheSameSharpComparisonRoomsActuallyGiveEveryOriginalMovingMaximalGermR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private def C30RTod5SharpCoreComparisonOrbitRoom.atLaterCut
    {G : ℝ→Cov2} {t : ℕ→ℝ} {w : ℕ→SpaceModel→ℝ} {s : ℝ} {x : SpaceModel}
    {V : Set SpaceModel} {N N' : ℕ}
    (A : C30RTod5SharpCoreComparisonOrbitRoom G t w s x V N) (late : N≤N') :
    C30RTod5SharpCoreComparisonOrbitRoom G t w s x V N' :=
  { A with weighted := fun n h=>A.weighted n (late.trans h) }

/-- Passage from the stored, actually solved sharp fill family to
one global graph. On the unchanged cofinal original sets, the
tensor and height are both read in the *same* actual old chart of
each compact double. Only fixed-compact height and comparison
angle prices are inputs, not a family of already selected local or
global limits. At the original parameter the output has its actual
unit normal and positive measured Killing lapse in the original DOC. -/
theorem c30rTod5_the_literal_cofinal_native_fills_and_physical_comparison_prices_give_one_uncut_section_with_its_own_original_unit_normal
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (K W : ℕ→Set (C30RBase H)) (Wsub : ∀ n,W n⊆K n)
    (ex : ∀ T : Set (C30RBase H),IsCompact T→∀ᶠ n in atTop,T⊆W n)
    (d : ∀ n,K n→ℝ) (p₀ : C30RBase H) (inK : ∀ n,p₀∈K n)
    [∀ n,T2Space (ActualFillingDouble (d n))]
    [∀ n,ChartedSpace SpaceModel (ActualFillingDouble (d n))]
    [∀ n,IsManifold CutModel ∞ (ActualFillingDouble (d n))]
    (A : ∀ n,ActualSpatialMetricAtlas (ActualFillingDouble (d n)))
    (F : ∀ n,C30RTod5ActualSameFillingSharpFamily (A n))
    (h : ∀ n,ActualFillingDouble (d n)→ᵇℝ) (t : ℕ→ℝ)
    (s : ℝ) (sI : s∈Icc (0:ℝ) 1) (tL : Tendsto t atTop (𝓝 s))
    (norm : ∀ᶠ n in atTop,h n (actualFillingDoubleIncl (d n) true ⟨p₀,inK n⟩)=0)
    (smooth : ∀ n p,ContDiffOn ℝ ∞ (h n∘((A n).chart p).symm) ((A n).chart p).target)
    (P : ∀ n,((F n).nativeSharp (t n)).pressureAdmissible (t n) (h n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual (A n) ((F n).nativeSharp (t n)) (t n) (h n)=0)
    (register :
      letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
      ∀ (n : ℕ) (p q : W n),q.val∈(extChartAt CutModel p.val).source→
        let X := actualFillingDoubleIncl (d n) true ⟨p.val,Wsub n p.property⟩
        let Y := actualFillingDoubleIncl (d n) true ⟨q.val,Wsub n q.property⟩
        let y := (extChartAt CutModel p.val) q.val
        Y∈((A n).chart X).source ∧ (A n).chart X Y=y ∧
        ∀ a : ℝ,(F n).G (t n) X y=
          c30rGSharpFromOriginal D Q p.val (t n) (actualAxisRepack.symm (a,y))) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
    let u (n : ℕ) := c30rTod5PositiveFillingHeightOnOriginalBase (K n) (d n) (h n)
    (∀ B : Set (C30RBase H),IsCompact B→∃ C : ℝ,∀ᶠ n in atTop,∀ q∈B,|u n q|≤C) →
    (∀ p : C30RBase H,∃ r>0,∃ N : ℕ,
      let x := c30rModelCenter H p
      let V := ball x r
      closedBall x r⊆(extChartAt CutModel p).target ∧
      (s=1 ∨ ∀ y∈V,∀ v : SpaceModel→ℝ,c30rOriginalF H (c30rLocalGraphInSpacetime D p v y)<1) ∧
      Nonempty (C30RTod5SharpCoreComparisonOrbitRoom
        (c30rGSharpFromOriginal D Q p) t (fun n=>c30rNativeHeight H (u n) p) s x V N)) →
    ∃ (k : ℕ→ℕ) (w : C30RBase H→ℝ) (σ : C30RBase H→H.actualOutsideOpen),
      StrictMono k ∧ ContMDiff CutModel RModel ∞ w ∧ w p₀=0 ∧
      ContMDiff CutModel STModel ∞ σ ∧
      (∀ p,σ p=D.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
        Tendsto (fun n=>u (k n) p) atTop (𝓝 (w p)) ∧
        c30rTod5CofinalNativeMaximalAt D Q s p (c30rNativeHeight H w p)) ∧
      (s=1→∀ p,
        let v := c30rNativeHeight H w p
        let y := c30rModelCenter H p
        let G := c30rSourceMetric D p
        let z := c30rHeightPoint v y
        let m := (σ p).val
        let N := (Real.sqrt (stationaryGraphPressure G (c30rHeightSlope v) z))⁻¹
        let n := mfderiv STModel STModel (c30rSourceRoom D p) z (stationaryGraphNormalCoord G (c30rHeightSlope v) z)
        H.g m n n= -1 ∧
        (∀ e : SpaceModel,H.g m n (mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p v) y e)=0) ∧
        -H.g m n (H.T m)=N ∧ 0<N) := by
  classical
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro u height angle
  have core := c30rTod5_each_actual_compact_original_room_gets_the_literal_cofinal_native_graph_and_tensor_reads
    D Q K W Wsub ex d A F h t register
  have U0 : ∀ᶠ n in atTop,u n p₀=0 := by
    filter_upwards [norm] with n z
    change c30rTod5PositiveFillingHeightOnOriginalBase (K n) (d n) (h n) p₀=0
    unfold c30rTod5PositiveFillingHeightOnOriginalBase
    rw [dite_eq_left (inK n)]
    exact z
  let X (n : ℕ) := ActualFillingDouble (d n)
  let D' (n : ℕ) : ActualFillingNativeADMAtlas (A n) := (F n).nativeSharp (t n)
  have localBook (p : C30RBase H) :
      (∃ a b : ℝ,∀ᶠ n in atTop,u n p∈Icc a b) ∧
      (∀ ε>0,∃ N : ℕ,∀ᶠ q in 𝓝 p,∀ n≥N,dist (u n q) (u n p)<ε) ∧
      ∀ k : ℕ→ℕ,StrictMono k→Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q s u k p) := by
    obtain ⟨r,rp,n₀,ct,regular,⟨R⟩⟩ := angle p
    let x := c30rModelCenter H p
    let e := extChartAt CutModel p
    let V := ball x r
    let B := closedBall x r
    have br : V⊆B := ball_subset_closedBall
    have BC : IsCompact B := isCompact_closedBall x r
    have xB : e p∈B := mem_closedBall_self rp.le
    have BC' : IsCompact (e.symm '' B) :=
      BC.image_of_continuousOn
        ((contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) p).continuousOn.mono ct)
    obtain ⟨J,jB⟩ := height (e.symm '' B) BC'
    obtain ⟨H₁,bound⟩ := eventually_atTop.mp jB
    obtain ⟨H₂,read⟩ := eventually_atTop.mp (core p B BC xB ct)
    let cut := max n₀ (max H₁ H₂)
    have m₀ : n₀≤cut := le_max_left _ _
    have m₁ : H₁≤cut := (le_max_left _ _).trans (le_max_right _ _)
    have m₂ : H₂≤cut := (le_max_right _ _).trans (le_max_right _ _)
    let a (n : ℕ) : X n := if T : H₂≤n then Classical.choose (read n T)
      else actualFillingDoubleIncl (d n) true ⟨p₀,inK n⟩
    have same (n : ℕ) (T : H₂≤n) :
        B⊆((A n).chart (a n)).target ∧
        EqOn (c30rNativeHeight H (u n) p) (h n∘((A n).chart (a n)).symm) B ∧
        ∀ t₀ y,y∈B→c30rGSharpFromOriginal D Q p (t n) (actualAxisRepack.symm (t₀,y)) =
          (D' n).metricAt (t n) (a n) (actualAxisRepack.symm (t₀,y)) := by
      simpa only [a,dif_pos T,D'] using Classical.choose_spec (read n T)
    have hprice (n : ℕ) (nn : cut≤n) (y : SpaceModel) (Y : y∈V) :
        c30rNativeHeight H (u n) p y∈Icc (-J) J :=
      abs_le.mp (bound n (m₁.trans nn) (e.symm y) (mem_image_of_mem e.symm (br Y)))
    exact c30rTod5_one_original_sharp_comparison_room_produces_all_its_cofinal_native_first_jet_limits
      D Q p X A D' a h t s sI tL u smooth P Z V isOpen_ball cut (-J) J
      (br.trans ct) regular hprice
      (fun n nn=>br.trans (same n (m₂.trans nn)).1)
      (fun n nn=>(same n (m₂.trans nn)).2.1.mono br)
      (fun n nn a y Y=>(same n (m₂.trans nn)).2.2 a y (br Y))
      ⟨R.atLaterCut m₀⟩
  obtain ⟨k,w,σ,km,ws,w0,σs,σread,moving⟩ :=
    c30rTod5_one_cofinal_original_height_retains_every_returned_physical_maximal_germ D Q s p₀ u
      U0 (fun p=>(localBook p).1) (fun p=>(localBook p).2.1) (fun k km p=>by
        obtain ⟨R⟩ := (localBook p).2.2 k km
        exact ⟨R.native⟩)
  refine ⟨k,w,σ,km,ws,w0,σs,σread,?_⟩
  intro s1 p v y G z m N n
  let e := extChartAt CutModel p
  have Yt : y∈e.target := e.map_source (mem_extChartAt_source p)
  have Yp : e.symm y=p := e.left_inv (mem_extChartAt_source p)
  have yD : DifferentiableAt ℝ v y := by
    have X : ContMDiffAt CutModel CutModel ∞ e.symm y :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds Yt)
    have Y : ContMDiffAt CutModel RModel ∞ (w∘e.symm) y := by
      apply ContMDiffAt.comp y _ X
      rw [Yp]
      exact ws.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp Y).differentiableAt (by simp)
  have zS : c30rInsideSource H p z := by
    change (actualAxisRepack z).2∈e.target
    rw [show (actualAxisRepack z).2=y from c30rHeightPoint_spatial v y]
    exact Yt
  have pos := (σread p).2.2.2.2
  change 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope v) z at pos
  rw [s1] at pos
  have G1 : c30rGSharpFromOriginal D Q p 1=G := by
    change c30rGSharpFromOriginal D Q p 1=c30rSourceMetric D p
    have lam : c30rSourceLambda 1=0 := by norm_num [c30rSourceLambda]
    have dens (x : M) : actualPhysicalD H Q.a Q.b Q.ψ 1 x=1 := by
      simp [actualPhysicalD,actualPhysicalChi,denominator]
    funext x
    have ratio : c30rSourceL D Q p 1 x=1 := by
      unfold c30rSourceL
      rw [lam]
      simp [dens]
    unfold c30rGSharpFromOriginal horizontalSharpMetric horizontalSharpBase
    rw [ratio,lam,dens]
    simp [sharpC,sharpQ]
  have N₀ := c30rTrueStationaryGraphUnitNormal D Q p 1 v y yD zS pos
  rw [c30rSharpIdentityAtOriginalParameter,G1] at N₀
  rw [G1] at pos
  have E : c30rSourceRoom D p z=m :=
    (c30rSourceRoom_reads_graph_event D p w).trans (congrArg Subtype.val (σread p).1).symm
  change H.g m n n= -1 ∧
    (∀ e : SpaceModel,H.g m n (mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p v) y e)=0) ∧
    -H.g m n (H.T m)=N∧0<N
  rw [←E]
  exact ⟨N₀.1,N₀.2.1,N₀.2.2,inv_pos.mpr (Real.sqrt_pos.mpr pos)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_literal_cofinal_native_fills_and_physical_comparison_prices_give_one_uncut_section_with_its_own_original_unit_normal
