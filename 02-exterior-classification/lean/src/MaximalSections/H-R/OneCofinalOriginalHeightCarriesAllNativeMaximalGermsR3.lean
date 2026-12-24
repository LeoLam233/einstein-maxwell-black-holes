import C30RTod5TheOriginalFillingLimitsGiveOneActualMaximalSectionR3
import C30RTod5OneCofinalHeightAcrossAllActualFillingSourcesR2
import DOC_ACTUAL_ORIGINAL_ORBIT_TOPOLOGY_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rTod5CofinalNativeMaximalAt
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (s : ℝ) (p : C30RBase H) (h : SpaceModel→ℝ) : Prop :=
  let y := c30rModelCenter H p
  let G := c30rGSharpFromOriginal D Q p s
  c30rTrueSharpGraphEquation G h y ∧
    0<stationaryGraphPressure G (c30rHeightSlope h) (c30rHeightPoint h y)

/-- Local input is the *actual* native solution returned from
compactness, referring back to the same receding original heights
and their true physical base points.  It need not choose a common
further subsequence with any other room. -/
structure C30RTod5CofinalReturnedNativeRoom
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (s : ℝ) (u : ℕ→C30RBase H→ℝ) (d : ℕ→ℕ) (p : C30RBase H) where
  V : Set SpaceModel
  openV : IsOpen V
  point : c30rModelCenter H p∈V
  inside : letI := H.actualOrbitChartedSpace
    V ⊆ (extChartAt CutModel p).target
  w : SpaceModel→ℝ
  smooth : ContDiffOn ℝ ∞ w V
  equation : c30rTod5CofinalNativeMaximalAt D Q s p w
  read : letI := H.actualOrbitChartedSpace
    ∀ y∈V,∃ (j : ℕ→ℕ) (x : ℕ→C30RBase H),Tendsto j atTop atTop ∧
      Tendsto x atTop (𝓝 ((extChartAt CutModel p).symm y)) ∧
      Tendsto (fun n=>u (d (j n)) (x n)) atTop (𝓝 (w y))

/-- Different cofinal fillings may use entirely different compact
doubles.  On the actual original quotient, the late local slope and
height prices select ONE normalized height.  Any native maximal
patch furnished by the R11 compactness estimate is a genuine germ of
that one height, not a second local branch.  Both parameters use this
construction with their own metrics, amplifications, and fillings. -/
theorem c30rTod5_one_cofinal_original_height_retains_every_returned_physical_maximal_germ
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (s : ℝ) (p₀ : C30RBase H) (u : ℕ→C30RBase H→ℝ)
    (u0 : ∀ᶠ n in atTop,u n p₀=0)
    (bounded : ∀ p,∃ a b : ℝ,∀ᶠ n in atTop,u n p∈Icc a b)
    (closeBy : ∀ (p : C30RBase H) (ε : ℝ),0<ε→
      ∃ N : ℕ,∀ᶠ q in 𝓝 p,∀ n≥N,dist (u n q) (u n p)<ε)
    (rooms : ∀ d : ℕ→ℕ,StrictMono d→∀ p,
      Nonempty (C30RTod5CofinalReturnedNativeRoom D Q s u d p)) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
    ∃ (d : ℕ→ℕ) (w : C30RBase H→ℝ) (σ : C30RBase H→H.actualOutsideOpen),
      StrictMono d ∧ ContMDiff CutModel RModel ∞ w ∧ w p₀=0 ∧
      ContMDiff CutModel STModel ∞ σ ∧
      (∀ p,σ p=D.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
        Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) ∧
        c30rTod5CofinalNativeMaximalAt D Q s p (c30rNativeHeight H w p)) ∧
      ∀ (p : C30RBase H) (j : ℕ→ℕ) (a : ℕ→C30RBase H),
        Tendsto j atTop atTop→Tendsto a atTop (𝓝 p)→
        Tendsto (fun n=>u (d (j n)) (a n)) atTop (𝓝 (w p)) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  letI : SecondCountableTopology (C30RBase H) := H.actualOutsideOrbitSecondCountable
  letI : Nonempty (C30RBase H) := ⟨p₀⟩
  obtain ⟨d,w,dm,_wC,wLim,moving⟩ :=
    c30rTod5_cofinal_actual_heights_with_local_tail_control_have_one_moving_limit u bounded closeBy
  let R (p : C30RBase H) := Classical.choice (rooms d dm p)
  have eq (p : C30RBase H) (y : SpaceModel) (Y : y∈(R p).V) :
      c30rNativeHeight H w p y=(R p).w y := by
    obtain ⟨j,x,J,X,U⟩ := (R p).read y Y
    exact tendsto_nhds_unique (moving ((extChartAt CutModel p).symm y) j x J X) U
  have germ (p : C30RBase H) :
      c30rNativeHeight H w p =ᶠ[𝓝 (c30rModelCenter H p)] (R p).w :=
    ((R p).openV.eventually_mem (R p).point).mono (fun y Y=>eq p y Y)
  have WC : ContMDiff CutModel RModel ∞ w := by
    intro p
    let e := extChartAt CutModel p
    have inS : p∈e.source := mem_extChartAt_source p
    have L : ContDiffAt ℝ ∞ (c30rNativeHeight H w p) (e p) :=
      ((R p).smooth.contDiffAt ((R p).openV.mem_nhds (R p).point)).congr_of_eventuallyEq (germ p)
    have LC : ContMDiffAt CutModel RModel ∞ (c30rNativeHeight H w p) (e p) :=
      contMDiffAt_iff_contDiffAt.mpr L
    have E : ContMDiffAt CutModel CutModel ∞ e p :=
      contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using inS)
    have R' := LC.comp p E
    have matchRead : w =ᶠ[𝓝 p] (c30rNativeHeight H w p) ∘ e :=
      ((isOpen_extChartAt_source p).eventually_mem inS).mono (fun q Qs=>
        congrArg w ((e.left_inv Qs).symm))
    exact R'.congr_of_eventuallyEq matchRead
  have zero : w p₀=0 := by
    have E : Tendsto (fun n=>u (d n) p₀) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((dm.tendsto_atTop.eventually u0).mono (fun n N=>N.symm))
    exact tendsto_nhds_unique (wLim p₀) E
  let σ : C30RBase H→H.actualOutsideOpen := fun p=>D.product (w p,p)
  have S : ContMDiff CutModel STModel ∞ σ := D.productSmooth.comp (WC.prodMk contMDiff_id)
  refine ⟨d,w,σ,dm,WC,zero,S,?_,moving⟩
  intro p
  refine ⟨rfl,D.orbit _ _,wLim p,?_⟩
  let y := c30rModelCenter H p
  let G := c30rGSharpFromOriginal D Q p s
  let h := c30rNativeHeight H w p
  have H₀ := (R p).equation
  change c30rTrueSharpGraphEquation G (R p).w y ∧
    0<stationaryGraphPressure G (c30rHeightSlope (R p).w) (c30rHeightPoint (R p).w y) at H₀
  change c30rTrueSharpGraphEquation G h y ∧
    0<stationaryGraphPressure G (c30rHeightSlope h) (c30rHeightPoint h y)
  refine ⟨(c30rTrueSharpGraphEquation_congr G h (R p).w y (germ p)).mpr H₀.1,?_⟩
  rw [c30rTrueGraphPressure_germ G h (R p).w y (germ p)]
  exact H₀.2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_cofinal_original_height_retains_every_returned_physical_maximal_germ
