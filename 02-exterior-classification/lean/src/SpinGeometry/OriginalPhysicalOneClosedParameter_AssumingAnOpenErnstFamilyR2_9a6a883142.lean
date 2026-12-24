import C30RSeatSpin.OriginalPhysicalOneTrueCompactComparisonAtlasPaysItsUniformWeightedAngleForEveryActualLaterGraphR2
import C30RTod5TheSameClosedPhysicalFamilyOpensAtBothActualParameterEndpointsR3

/-! The proof of the compact weighted angle uses an open coordinate
room. The actual installed family has only its true closed positive
parameter range. A relative parameter chart (a square at either
endpoint) supplies the missing open coordinate without extending,
clipping, or changing that actual family or any of its graphs. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

private theorem same_native_stationary_family_read_every_true_time
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (r : ℝ) (p : B) (z : SpaceTimeModel) :
    (F.nativeSharp r).metricAt 0 p z=F.G r p (actualAxisRepack z).2 := by
  let y := (actualAxisRepack z).2
  have e : (F.nativeSharp r).metricAt 0 p z=
      (F.nativeSharp r).metricAt 0 p (actualFillingNativeADMRead p y) := by
    simp only [y,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  exact e.trans (F.nativeSharpReadsAllOriginalMetricSlots r 0 p y)

/-- Uniform native angle for the same later positive solutions on
one actual fixed comparison block. Positivity and the future sign
are used only near the specified physical parameter, and no off-band
derivative of the chosen filled tensor is required. -/
theorem c30rTod2_the_closed_positive_sharp_band_pays_the_actual_fixed_weighted_angle_on_the_same_filled_graphs_even_at_its_endpoint
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ) (δ₀ : 0<δ) (δ₁ : δ<1)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (C : ∀ r∈Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F r)
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
        actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b))
    (initial : ∀ r (R : r∈Icc δ (1:ℝ)),∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp r).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),(C r R).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ)) (conv : Tendsto t atTop (𝓝 s))
    (u : ℕ→B→ᵇℝ) (UC : ∀ n p,ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target)
    (P : ∀ n,(F.nativeSharp (t n).val).pressureAdmissible 0 (u n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual A (F.nativeSharp (t n).val) 0 (u n)=0)
    (K : Set B) (Kc : IsCompact K) (V : Set B) (Vo : IsOpen V) (KV : K⊆V)
    (w : B→ℝ) (wC : Continuous w)
    (WC : ∀ p,ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target)
    (lo hi rim : ℝ) (h : lo≤hi) (rim₁ : 1≤rim) (wH : ∀ x∈K,w x∈Icc lo hi)
    (ε : ℝ) (εp : 0<ε)
    (temp : ∀ r∈Icc δ (1:ℝ),|r-s.val|<ε→∀ p z,
        (actualAxisRepack z).2∈(A.chart p).target→(A.chart p).symm (actualAxisRepack z).2∈V→
        0<graphActualClockSquare ((F.nativeSharp r).metricAt 0 p)
          (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) (1+(hi-lo))) z)
    (hand : ∀ r (R : r∈Icc δ (1:ℝ)),|r-s.val|<ε→∀ p y,
      y∈(A.chart p).target→(A.chart p).symm y∈V→
      let z := actualAxisRepack.symm (lo,y)
      let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) (1+(hi-lo))
      0<fderiv ℝ θ z (actualAxisRepack.symm (1,(C r R).v p y)))
    (n₀ : ℕ)
    (height : ∀ n≥n₀,∀ x∈K,u n x∈Icc lo hi)
    (boundary : ∀ n≥n₀,∀ x∈K\interior K,
      let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) (fun p=>(UC n p).of_le (by simp)) (P n)
      R.writtenFixedComparisonAngle w x (A.chart x x)≤rim) :
    ∃ N M,1≤M ∧ ∀ n≥N,∀ x∈K,
      let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) (fun p=>(UC n p).of_le (by simp)) (P n)
      R.writtenFixedComparisonAngle w x (A.chart x x)∈Icc 1 M := by
  obtain ⟨ρ,χ,e,ep,ρc,χc,ρ₀,χ₀,back,mem⟩ := c30rTod5_actual_closed_parameter_chart δ δ₀ δ₁ s
  have bh : ρ ⁻¹' ball (s.val) ε∈𝓝 (0:ℝ) :=
    ρc.continuous.continuousAt.tendsto.eventually (show ball s.val ε∈𝓝 (ρ 0) by rw [ρ₀]; exact ball_mem_nhds _ εp)
  obtain ⟨b,bp,bh⟩ := Metric.mem_nhds_iff.mp bh
  let a := min e b/2
  have ap : 0<a := half_pos (lt_min ep bp)
  have ae : a<e := (half_lt_self (lt_min ep bp)).trans_le (min_le_left _ _)
  have ab : a<b := (half_lt_self (lt_min ep bp)).trans_le (min_le_right _ _)
  let J := Icc (-a/2) (a/2)
  let U := Ioo (-a) a
  have JU : J⊆U := by intro r R; exact ⟨by linarith only [R.1,ap],by linarith only [R.2,ap]⟩
  have rBand (r : ℝ) (R : r∈U) : ρ r∈Icc δ (1:ℝ) :=
    mem ⟨by linarith only [R.1,ae],by linarith only [R.2,ae]⟩
  have rClose (r : ℝ) (R : r∈U) : |ρ r-s.val|<ε := by
    have Br : r∈ball (0:ℝ) b := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ⟨by linarith only [R.1,ab],R.2.trans ab⟩
    have p : ρ r∈ball s.val ε := bh Br
    rwa [Metric.mem_ball,Real.dist_eq] at p
  let G := F.readParameter ρ
  have Gread (r : ℝ) (p : B) (z : SpaceTimeModel) :
      (G.nativeSharp r).metricAt 0 p z=F.G (ρ r) p (actualAxisRepack z).2 :=
    same_native_stationary_family_read_every_true_time A G r p z
  let O (p : B) : Set (ℝ×SpaceTimeModel) := U×ˢ
    ((fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' ((A.chart p).target∩(A.chart p).symm ⁻¹' V))
  have Oo (p : B) : IsOpen (O p) :=
    isOpen_Ioo.prod (((A.chart p).continuousOn_symm.isOpen_inter_preimage
      (A.chart p).open_target Vo).preimage (continuous_snd.comp actualAxisRepack.continuous))
  let proj : SpaceTimeModel→L[ℝ]SpaceModel :=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  have jG (p : B) (i j : Ix4) :
      ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>(G.nativeSharp z.1).metricAt 0 p z.2 i j) (O p) := by
    let f (z : ℝ×SpaceTimeModel) : ℝ×SpaceModel := (ρ z.1,proj z.2)
    have df : ContDiff ℝ ∞ f := (ρc.comp contDiff_fst).prodMk (proj.contDiff.comp contDiff_snd)
    have price := (joint p i j).comp df.contDiffOn
      (show MapsTo f (O p) (Icc δ (1:ℝ)×ˢ(A.chart p).target) from fun z H=>⟨rBand z.1 H.1,H.2.1⟩)
    have eq : (fun z : ℝ×SpaceTimeModel=>(G.nativeSharp z.1).metricAt 0 p z.2 i j)=
        (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 i j)∘f := by
      funext z
      exact congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i j) (Gread z.1 p z.2)
    rw [eq]
    exact price
  let C' (r : ℝ) (R : r∈J) : C30RTod5PhysicalFutureAffineColumn A G r :=
    let old := C (ρ r) (rBand r (JU R))
    ⟨old.v,old.regular,old.actualChange,old.actualTimelike⟩
  obtain ⟨M,M₁,est⟩ :=
    c30rTod2_one_genuine_compact_clock_and_its_actual_finite_ambient_readers_pay_uniform_core_or_join_angles_for_the_same_positive_maximal_graphs
      A G J isCompact_Icc K Kc V Vo KV w wC WC lo hi rim h rim₁ wH O Oo
      (by
        intro p r y R Y Yv t _
        refine ⟨JU R,?_⟩
        change (actualAxisRepack (actualAxisRepack.symm (t,y))).2∈(A.chart p).target∩(A.chart p).symm ⁻¹' V
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨Y,Yv⟩)
      (fun p z H=>H.2.1) jG
      (fun p z H=>by rw [Gread]; exact isUnit_iff_ne_zero.mpr (F.negative (ρ z.1) p _ H.2.1).ne)
      (fun p z H=>temp (ρ z.1) (rBand z.1 H.1) (rClose z.1 H.1) p z.2 H.2.1 H.2.2)
      C'
      (fun r R=>Lor (ρ r) (rBand r (JU R)))
      (fun r R=>initial (ρ r) (rBand r (JU R)))
      (fun r R=>hand (ρ r) (rBand r (JU R)) (rClose r (JU R)))
  have χconv : Tendsto (fun n=>χ (t n)) atTop (𝓝 0) := by
    simpa only [χ₀,Function.comp_def] using χc.continuousAt.tendsto.comp conv
  have Jnear : J∈𝓝 (0:ℝ) := Icc_mem_nhds (by linarith only [ap]) (by linarith only [ap])
  obtain ⟨b,Jb⟩ := eventually_atTop.1 (χconv.eventually Jnear)
  refine ⟨max n₀ b,M,M₁,?_⟩
  intro n N x XK
  have n0 : n₀≤n := (le_max_left _ _).trans N
  let p := χ (t n)
  have pJ : p∈J := Jb n ((le_max_right _ _).trans N)
  have eN : G.nativeSharp p=F.nativeSharp (t n).val := by
    change F.nativeSharp (ρ (χ (t n)))=F.nativeSharp (t n).val
    rw [back (t n)]
  have pP : (G.nativeSharp p).pressureAdmissible 0 (u n) := eN.symm ▸ P n
  have pZ : actualFillingCompactADMPhysicalResidual A (G.nativeSharp p) 0 (u n)=0 :=
    eN.symm ▸ Z n
  have angleEq (D₁ D₂ : ActualFillingNativeADMAtlas A) (d : D₁=D₂)
      (b₁ : D₁.pressureAdmissible 0 (u n)) (b₂ : D₂.pressureAdmissible 0 (u n)) (x : B) :
      (D₁.registerSameHeight 0 (u n) (fun k=>(UC n k).of_le (by simp)) b₁).writtenFixedComparisonAngle w x (A.chart x x)=
        (D₂.registerSameHeight 0 (u n) (fun k=>(UC n k).of_le (by simp)) b₂).writtenFixedComparisonAngle w x (A.chart x x) := by
    subst D₂
    rfl
  have pB : ∀ x∈K\interior K,
      let R := (G.nativeSharp p).registerSameHeight 0 (u n) (fun k=>(UC n k).of_le (by simp)) pP
      R.writtenFixedComparisonAngle w x (A.chart x x)≤rim := by
    intro x X
    exact (angleEq _ _ eN pP (P n) x).trans_le (boundary n n0 x X)
  have E := est p pJ (u n) (UC n) pP pZ (height n n0) pB x XK
  exact Eq.mp (congrArg (fun b : ℝ=>b∈Icc 1 M) (angleEq _ _ eN pP (P n) x)) E

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_closed_positive_sharp_band_pays_the_actual_fixed_weighted_angle_on_the_same_filled_graphs_even_at_its_endpoint

